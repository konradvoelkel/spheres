# Atlas of Spheres — Specification v0.3

Repository `spheres` (named `motivic-sphere-atlas` until 2026-12-05). This text began on 2026-12-04 as
v0.2 of the "Unstable Motivic Homotopy Atlas", expanding the v0.1 brief (repository layout, YAML + JSON
Schema, Lean stubs, static browser). v0.3 (§13, the same day) widened it to a family of atlases; later
sections are dated. Where an early passage no longer holds, it says "replaced on <date> by …" and points
to the section that holds now. Section numbers are stable: other files cite them.

The site: **https://spheres.konradvoelkel.com** (a staging site with `noindex` until 2026-12-07, public and indexed since).

Markers used below: **⚠ verify** = a mathematical claim or locator that must be checked
against the primary source before any entry carrying it may leave `verification: unverified`.
**[Q n]** = depends on an open question (§12).

---

## 0. Purpose and non-goals

**Purpose.** A curated, citeable, machine-checkable atlas of what is known about the
unstable $\mathbb{A}^1$-homotopy sheaves and groups $\pi_{a,b}(S^{p,q})$ of motivic spheres
over various bases: the value (or the best known bounds or extension), the hypotheses, the
literature with theorem-level locators, the techniques used, and what each result says
downstream about classical, real, $C_2$-equivariant and stable homotopy groups.
Since v0.3 (§13) the same holds for every atlas of the family (motivic, $\eta$-periodic,
classical, $C_2$-equivariant, étale; unstable and stable), each first-class.

**Non-goals.**
- Not a computation engine: no spectral sequence solver, no automatic derivation beyond a
  small, explicit set of declared rules (§2.4). One exception: the programs that compute Ext tables, whose output is checked
  against the literature or by Lean; differentials are never derived by a program.
- Not a reproduction of stable charts. v0.2 let stable results enter only where they say
  something about unstable groups; replaced on 2026-12-04 by §13: the stable atlases are
  first-class and hold groups taken from published tables and theorems (the classical stable
  window reaches stem 126). The atlas records groups with sources at locators. Since 2026-12 it also records the steps by
  which stable groups are computed, as far as they connect its atlases (Ext tables, differentials and extensions, §13.38), and
  the elements of the groups with the relations between them (§13.39). It does not redraw published charts: an Ext table is
  computed here and compared with the literature, and a differential is an item with a source.
- The Lean track does not formalize $\mathbb{A}^1$-homotopy theory. It is a *statement
  registry* plus a *roadmap of missing mathlib notions* (§5). Nothing in the atlas may claim
  "proved in Lean" while a statement depends on placeholder axioms.

---

## 1. Mathematical conventions (normative; also rendered as `/conventions/`)

Every entry is interpreted under these conventions; `conventions_version` in the YAML pins
them, and a change of convention bumps it and requires a migration script.

### 1.1 Spheres

$$S^{p,q} := S^{p-q}_s \wedge \mathbb{G}_m^{\wedge q}, \qquad p-q \ (\text{simplicial degree}),\quad w := q \ (\text{weight}).$$

v0.2 wrote $s := p-q$ for the simplicial degree. Since v0.3 the letter $s$ means only the
topological degree (the stem) of the stable groups $\pi_{s,w}(\mathbb{1})$ and $\pi^{C_2}_{s,w}$ (§13.1);
the simplicial degree is written $p-q$.

So $S^{1,0} = S^1_s$, $S^{1,1} = \mathbb{G}_m$, $S^{2,1} \simeq \mathbb{P}^1 \simeq \mathbb{A}^1/\mathbb{G}_m$,
$\mathbb{A}^n\smallsetminus 0 \simeq S^{2n-1,n}$.

**Unstable means $p \ge q \ge 0$ and $a \ge b \ge 0$.** A sphere with $p<q$ would need a negative
number of simplicial circles and does not exist as a space. The v0.1 brief proposed a
*warning* for $p<q$; v0.2 makes it an **error** unless the entry has `regime: stable`
(where negative and virtual spheres are legitimate).

### 1.2 Homotopy sheaves and groups

- $\pi_{a,b}(X)$ is the Nisnevich sheaf on $\mathrm{Sm}_k$ associated with
  $U \mapsto [S^{a,b}\wedge U_+, X]_{\mathbb{A}^1,*}$. Equivalently, for pointed connected $X$,
  $\pi_{a,b}(X) \cong \big(\pi^{\mathbb{A}^1}_{a-b}(X)\big)_{-b}$ (iterated contraction). ⚠ verify the exact
  hypotheses and the locator in Morel's book.
- `level` of an entry: `sheaf` (the sheaf) or `sections` (its value on the base, i.e. a group
  $[S^{a,b},X]$ over $k$). The v0.1 "sheaf vs. global sections" filter maps onto this. (A third
  level `field_sections` was dropped in implementation: sections over finitely generated field
  extensions add nothing the sheaf does not already say.)
- `group_kind`: `pointed_set` when $a-b=0$; `group` (possibly non-abelian) when $a-b=1$;
  `abelian` when $a-b\ge 2$. The validator enforces the compatible kinds.

### 1.3 Coordinates (the grid's axes)

For an entry $\pi_{a,b}(S^{p,q})$ define

| name | formula | meaning |
|---|---|---|
| topological stem | $k := a-p$ | what **complex** realization sees: $\pi_a(S^p) = \pi_{p+k}(S^p)$ |
| weight shift | $t := b-q$ | |
| Milnor–Witt stem | $m := k-t = (a-b)-(p-q)$ | what **real** realization sees: $\pi_{a-b}(S^{p-q})$ |

The default grid for a fixed target sphere plots **$x = m$, $y = t$** ("Milnor–Witt view"):
Morel's connectivity region is then exactly the half-plane $x<0$ and Morel's computation
is the column $x=0$. A toggle switches to **$x=k$, $y=t$** ("topological view"). The stable
coordinates $\pi_{k,t}(\mathbb{1})$ are the targets of the stabilization map.

### 1.4 Value vocabulary

Values are written with a fixed macro set shared by KaTeX and the docs (`web/katex-macros.json`):
`\KMW_n` ($\mathbf{K}^{MW}_n$), `\KM_n` ($\mathbf{K}^M_n$), `\GW`, `\W`, `\I^n`,
`\GWsh^j_i` (Hermitian $K$-theory sheaves), `\Gm`, plus $\mathbb{Z}$, $\mathbb{Z}/n$, $0$, `?`.
Contraction rules used by derived cells: $(\mathbf{K}^{MW}_n)_{-1} = \mathbf{K}^{MW}_{n-1}$,
$\mathbf{K}^{MW}_0 = \mathbf{GW}$, $\mathbf{K}^{MW}_{n} = \mathbf{W}$ for $n<0$,
$(\mathbb{G}_m)_{-1} = \mathbb{Z}$, $\mathbb{Z}_{-1} = 0$. ⚠ verify each with a locator.

### 1.5 Bases and hypotheses

Bases carry **properties**, entries carry **requirements**; the validator checks every
specialization edge (an entry over `perfect_field` with `requires: [char_ne_2]` may be
specialized to `C`, `R`, `F_q` with $q$ odd, but not to `F_q` with $q$ even).

| base id | label | properties |
|---|---|---|
| `perfect_field` | perfect field $k$ | field, perfect |
| `C` | $\mathbb{C}$ | char 0, alg. closed, complex embedding |
| `R` | $\mathbb{R}$ | char 0, real embedding (hence complex too via $\mathbb{R}\subset\mathbb{C}$) |
| `number_field` | number field $F$ | char 0, perfect; real/complex places vary |
| `p_adic_field` | $p$-adic field $F$, finite over $\mathbb{Q}_p$ | char 0, perfect, infinite, $p$-adic; motivic stable atlas only (§13.18) |
| `F_q` | finite field $\mathbb{F}_q$ | perfect, char $p$; parity of $q$ as a parameter |
| `Spec_Z` | $\mathrm{Spec}\,\mathbb{Z}$ | not a field; Morel's field theorems do **not** apply automatically |

Requirement vocabulary (initial): `perfect`, `infinite`, `char_ne_2`, `char_0`,
`char_ne_2_3` (some 3-local statements); since 2026-12-05 also `residue_char_odd`, for items
over `p_adic_field` (§13.18). Over `Spec_Z` most unstable cells will be
`open_unknown`; that is an honest, useful answer and the UI shows it as such.

---

## 2. Data model (`data/atlas.yaml`)

One human-edited YAML file remains the single source of truth. The first line binds the
schema for editor completion: `# yaml-language-server: $schema=../schema/atlas.schema.json`.
A formatter (`scripts/fmt_atlas.py`, ruamel round-trip) keeps a canonical key order and
entry order (by target $(p,q)$, then source $(a,b)$, then base) so diffs stay readable;
CI fails on unformatted input.

### 2.1 Top level

Schema 1 (a top-level `display`, `realizations`, `external_targets`) was replaced on 2026-12-04
by schema 2 (§13.5). The top level now:

```yaml
schema_version: 2
conventions_version: 2
title: Atlas of Spheres
license: {data: CC-BY-4.0, code: Apache-2.0}
atlases: [...]        # id, label, kind, path, bases, display window, default sphere and base (§13.1, §13.5)
vocabularies: {bases, requirements, technique_categories, techniques, maps, sheaves, symbols}
references: [...]     # §2.6
rules: [...]          # derived-cell rules, §2.4
map_rules: [...]      # what a map does on a region, §13.5, §13.12, §13.19
families: [...]       # parameterized entries, §2.3
tables: [...]         # values taken over from a published table, §13.5, §13.10
entries: [...]        # individual entries, §2.2
notes: [...]          # §13.7
problems: [...]       # §13.13
errata: [...]         # §13.14
efforts: [...]        # formalizations and tools, §13.17
formalization_targets: [...]  # §13.17
```

### 2.2 Entry

```yaml
- id: pi_3_2_of_s_2_1                 # ^[a-z0-9_]+$, never reused; see `supersedes`
  title: Unstable motivic Hopf map group
  target: {p: 2, q: 1}                # S^{2,1} ≃ P^1
  source: {a: 3, b: 2}                # π_{3,2}: k=1, t=1, m=0
  base: {id: perfect_field, requires: [char_ne_2]}   # ⚠ verify hypotheses
  level: sheaf                        # sheaf | sections
  group_kind: abelian                 # pointed_set | group | abelian
  regime: unstable                    # unstable | stable_range | stable
  status: proved                      # proved | conditional | conjecture | open_unknown
  value:
    latex: '\GW'                      # '?' allowed only for open_unknown
    plain: GW
    zero: false
    generators: [{latex: '\eta', note: 'class of the Hopf map A^2∖0 → P^1'}]
    # optional, for results known only up to extension:
    # extension: {sub: '\KMW_2', quotient: '\Gm', central: true, split: unknown}
    # optional, for open_unknown cells:
    # bounds: {contains: ['\mathbb{Z}/24'], surjects_onto: ['\GWsh^3_4'], note: ...}
  statement: >-
    $\pi_{3,2}(\mathbb{P}^1)\cong(\pi^{\mathbb{A}^1}_1\mathbb{P}^1)_{-2}\cong\KMW_0=\GW$, generated by $\eta$.
  sketch: >-
    Contract the central extension $1\to\KMW_2\to\pi_1^{\mathbb{A}^1}(\mathbb{P}^1)\to\Gm\to1$
    twice; $(\Gm)_{-2}=0$.
  techniques:
    - {id: hopf_fiber_sequences, role: primary}       # primary | contributory | verification
    - {id: contractions, role: contributory}
  citations:
    - {ref: Morel2012, locator: 'Thm ? (π_1 of P^1)', note: null}   # locator required for proved
  derived_from: [{entry: pi1_p1_extension, via: contraction}]
  conditional_on: []                  # entry ids; non-empty iff status == conditional
  supersedes: null
  implications:                       # targets are COMPUTED (§2.5); authors add only what is known
    - {realization: complex_betti, at_base: C, map: iso,
       note: 'GW(C)=Z → π_3(S^2)=Z, η ↦ Hopf map'}         # ⚠ verify
    - {realization: stabilization, map: surjective,
       note: 'GW → W = π_{1,1}(1); the hyperbolic form dies'}  # ⚠ verify
  verification:
    level: unverified                 # unverified | citation_checked
    by: null
    date: null
    note: null
  lean:
    status: stub                      # none | stub | partial | proved
    declaration: AtlasOfSpheres.Unstable.pi_3_2_of_s_2_1
    file: null                        # default: lean/AtlasOfSpheres/Unstable/S_2_1.lean
    statement: null                   # optional non-generated Lean statement, §5.2
    mathlib_targets: [grothendieck_witt_ring, a1_homotopy_sheaf, contraction]
  added: 2026-12-04
```

New relative to v0.1: `level` refined, `group_kind`, `regime`, `value.extension`,
`value.bounds`, `derived_from`, `supersedes`, `verification` (separate from truth `status`),
`implications[*].at_base` and `map`, `lean.statement`, `added`.

**Why `verification` is separate from `status`.** `status` is the state of mathematics
(is it proved?). `verification` is the state of *this atlas* (has someone checked that the
cited theorem says what the entry says?). An entry can be `proved` and `unverified` at the
same time, and the UI shows both. Seed content drafted by Claude starts `unverified`; it
reaches `citation_checked` only after the cited statement has been read at the stated
locator. There is no third level (Konrad, 2026-12-07; `expert_reviewed` retired): the last step is a Lean proof,
and the UI marks an item "proved in Lean" when the audit (§5.3) finds all its Lean statements proved. [Q2]

#### 2.2.1 Status `announced` (2026-12-04)

`status: announced` is a result its authors stated without a proof, e.g. a note in the Proc. Japan Acad. that
announces values proved later in a memoir (Oda 1977, Mimura–Mori–Oda 1974). Order of strength:
proved > announced > conditional > conjecture > open_unknown (`model.STATUS_ORDER`, so a value derived from an
announced one is at most announced).

- Like `proved`, it needs a citation with a locator (E041): the announcement itself.
- An announced value may sit on the same cell, base and localization as a value of another status, from another
  item: no E060 (two announced values there still are one). The resolver prefers the other value at equal origin
  (`_rank`: localization, origin, announced, base), so the announcement is shown only where nothing else of its
  origin is known. **W043**: the two values differ (Oda's announced $\pi_{39}(S^6)$ against Yang–Wu's).
- Shown as `✓*` in the grid, a dotted badge "announced", in the legend, the status filter, the contribution form
  and the conventions. Lean: as `proved` (a cited statement, proof `sorry`).

### 2.3 Families (parameterized entries)

Many results are uniform in the indices. A family is expanded into cells inside the
`display` window at build time; it is cited, verified and tagged once.

```yaml
- id: morel_line
  title: Morel's computation on the Milnor–Witt line
  params: [s, q, b]
  where: 's >= 2 or (s == 1 and q >= 2)'     # tiny grammar: ints, + - , comparisons, and/or
  target: {p: 's + q', q: 'q'}
  source: {a: 's + b', b: 'b'}
  base: {id: perfect_field, requires: []}    # ⚠ verify
  level: sheaf
  status: proved
  value: {latex: '\KMW_{{q-b}}', plain: 'K^MW_{q-b}'}   # {{…}} = evaluated, then \KMW_{n<0} → \W
  techniques: [{id: morel_unstable_connectivity, role: primary}, {id: contractions, role: contributory}]
  citations: [{ref: Morel2012, locator: '⚠ verify'}]
```

Expressions are parsed with Python's `ast` against a whitelist (names, integer constants,
`+`, `-`, comparisons, `and`, `or`) — never `eval`.

As built (2026-12-04): also `*`, `%`, `not`, integer division `//` by a positive constant (Lean `/`, which
agrees for a positive divisor), and two functions of one argument, computed exactly in `scripts/atlas/expr.py`:
`adams_m(k)`, Adams' $m(2s)$ for the stem $k=4s-1$ (the denominator of $B_{2s}/4s$, so 24, 240, 504, 480, 264 for
$k=3,7,11,15,19$; J(X) IV), an error for other $k$; and `landweber_b(n)`, Landweber's $b_n$ (Ann. of Math. 89,
1969, §2: $a_n=2^{\theta(n)}$, $\theta(n)=\#\{0<k<n: k\equiv0,1,2,4 \bmod 8\}$, $b_n=2a_n$, or $4a_n$ for
$4\mid n$). Later added: `two_part(n)`, `is_prime(n)` (false below 2), and for the classical groups (§13.34) `factorial(n)` and `gcd24(n)`, $\gcd(n,24)$. A function has no Lean rendering, except `is_prime(n)`, which is
`Nat.Prime (Int.toNat n)` (2026-12-07, §5.7), `two_part(n)`, `factorial(n)` and `gcd24(n)`, which are `twoPart n`, `factorialZ n` and `gcd24 n` (2026-12-17), and `adams_m(k)`, which is `adamsM k` in `Core.lean`, the denominator of
mathlib's `bernoulli (2s) / 4s` as a natural number (2026-12-10): an item that needs another one in Lean is skipped
(category `expression`).

#### 2.3.1 Templated bounds (2026-12-04)

A family's `value.bounds` (`contains`, `surjects_onto`, `note`) may hold `@{expr}` templates in its parameters, like
`value.latex`; they are evaluated per cell, so an open family can say what is known on every cell (Adams, J(X) IV:
the image of $J$ in the stems $8s-1$):

```yaml
- id: adams_im_j_8s_minus_1
  atlas: classical_stable
  params: [s]
  where: s >= 1
  source: {k: '8*s - 1'}
  base: {id: integral}
  level: sections
  status: open_unknown
  value:
    latex: '?'
    plain: '?'
    bounds:
      contains: ['\mathbb{Z}/@{adams_m(8*s - 1)}']
      note: 'the image of $J$, of order $m(@{4*s})$'
  ...
```

The validator compiles every template (E050); a function outside its domain on a cell of the window fails the
expansion (E050). Every candidate carries its bounds (entries and table cells as written, family cells filled); the
drawer shows them as "Known", the family page shows the templates, a table page the bounds of each cell.

`nonzero: true` (Konrad, 2026-12-07) says that the group is not 0, for an open value that names no subgroup or
quotient (Ivanov–Mikhailov–Wu: $\pi_i(S^2)$, $\pi_i(S^3)$ nonzero for $i\geq2$; the 70-stem, whose two alternatives
are both nonzero). The note says why. The drawer shows "≠ 0" for such a value; in Lean it is `Nontrivial G` (§5.7).
**E094**: an open value bounded `nonzero` on a cell where an entry, table cell, family or vanishing rule says 0, on a
shared base and in the same localization.

#### 2.3.2 The order of a group whose structure is not known (Konrad, 2026-12-23)

A spectral sequence often gives the order of a group and not the group (Baer 2026, arXiv 2609.23984, Tables 2–5: the 2-primary part of
$\pi_{n+s}(S^n)$, $s\leq50$). An open value may say so in `value.bounds.order`:

```yaml
value:
  latex: '?'
  plain: '?'
  bounds:
    order: {p: 2, log_min: 6, log_max: 8}   # 2^6 ≤ order ≤ 2^8; both the same: the order is known
```

- **Meaning.** The order of the $p$-primary **torsion** of the group. So it also makes sense beside a free summand, and a source that gives orders of finite
  groups only says nothing on the others. `log_min` left out is 0, `log_max` left out is no upper bound; one of the two is required.
- **Base.** The integral base, or the one that is the $p$-primary part. Never on a value rationalized, with a characteristic inverted, or completed at another prime.
- **E104.** $p$ not a prime, `log_min` above `log_max`, or a wrong base; a value on the cell (entry, table cell, family, vanishing rule; also the integral
  value against the $p$-primary base, and the other way round) whose $p$-primary torsion has another order; two such statements with no order in common. It does not
  compare with `contains` and `surjects_onto`.
- **Shown** in "Known", like the other bounds: "2-primary torsion of order $2^8$", "of order between $2^6$ and $2^8$", in the drawer, on the pages of the cell, the item and
  the table. The cell stays open and shows "?". The cells file carries it as `bounds.order`. An order stated on the $p$-primary base stands in the drawer on the default
  base too, with its source, unless the whole group is shown there (Konrad, 2026-12-23).
- **Transport** along an isomorphism keeps it, like the other bounds. **Wild guesses** keep to it (§6.3).
- **Lean.** No statement: an item that says only an order is open there, like one with only a note.

An order of $2^1$ is the group $\mathbb{Z}/2$, and is entered as this value. The first data are Baer's orders in the stems 33 to 50 (tables
`baer_orders_stems_33_50` and `baer_order_two_stems_36_48`).

### 2.4 Rules (derived cells)

Rules are like families but state *relations* rather than values:

| rule id | content | status |
|---|---|---|
| `morel_vanishing` | $\pi_{a,b}(S^{p,q}) = 0$ when $m<0$, over perfect fields | ⚠ verify locator |
| `hopf_iso` | $\pi_{a,b}(S^{2,1}) \cong \pi_{a,b}(S^{3,2})$ for $a-b\ge 2$ ($\mathbb{G}_m$-torsor $\mathbb{A}^2\smallsetminus 0\to\mathbb{P}^1$, $\mathbb{G}_m$ is $\mathbb{A}^1$-discrete) | ⚠ verify |
| `freudenthal_range` | $\Sigma_{\mathbb{P}^1}$ is an iso on $\pi_{a,b}$ in a cited range (Asok–Bachmann–Hopkins) | implemented as the map rules `abh_p1_freudenthal_iso` (iso for $s,w\geq2$, $m\leq\min(s,w)-2$) and `abh_p1_freudenthal_edge` (onto at $m=\min(s,w)-1$) on `stab_motivic`, characteristic $0$, sheaf level; the reading is logged in `docs/VERIFICATION.md` (2026-12-04, re-read 2026-12-07) |
| `specialization` | an entry over a base specializes to every base whose properties meet its requirements | mechanical |

**Cell resolution.** A cell is (target, source, base, level). Precedence: explicit entry on
that base > explicit entry on a more general base (specialized) > family > rule. If two
sources disagree (e.g. an explicit nonzero value inside `morel_vanishing`) the validator
fails with both ids. Two explicit entries on the same cell are an error unless one
`supersedes` the other. An open item that gives no value, only "?" (with or without bounds), ranks after
every candidate with a value on the same cell, base and localization, whatever their origins: a bound does not hide
a group derived elsewhere, for example along an isomorphism rule; it stays shown beside the value (Konrad,
2026-12-06, after π₂₅(S²) showed "?" beside π₂₅(S³) = ℤ/210).

#### 2.4.1 Exponent rules (2026-12-04)

A rule of `kind: exponent` bounds the exponent of the groups in a region without giving them: for every prime $p$
it names, $p^e$ annihilates the $p$-primary torsion of every group in the region (Selick: $p$ kills the $p$-primary
part of $\pi_k(S^3)$, $k>3$, $p$ odd; Cohen–Moore–Neisendorfer: $p^n$ for $S^{2n+1}$; James: $4^n$ at 2).

```yaml
- id: selick_odd_exponent_s3
  atlas: classical_unstable
  title: Odd-primary exponent of the 3-sphere
  kind: exponent
  where: n == 3 and i > 3             # the region, over the kind's coordinates (as vanishing rules)
  exponent: {prime: odd, power: 1}    # prime: a prime, `odd` or `all`; power: an integer or an expression
  base: {id: integral}                #   in the same coordinates, e.g. '(n - 1) // 2' for S^{2m+1}
  status: proved
  statement: ...
  techniques: []
  citations: [{ref: Selick1978, locator: 'Theorem, p. 407'}]
  verification: {level: citation_checked, by: ..., date: ...}
  added: 2026-12-04
```

- The rule gives no value and no candidate. Its cells carry the bound as a constraint: the drawer shows it
  ("3¹ kills the 3-primary part") over the bases the rule applies to; the rule page says how many cells of the
  window lie in its region.
- **E069**: an entry, table cell or family value in the region, on a base the rule applies to, with a summand
  $\mathbb{Z}/p^f$, $f>e$ (`Z/9` where 3 kills the 3-part). Free summands have no $p$-torsion; opaque summands are not
  counted. A value completed at $q$ is checked at $q$ only, a rule completed at $q$ speaks of $q$ only; a value or rule
  with the characteristic inverted is not checked. E050: `exponent` missing or on another kind, a power that does not
  compile or is negative in the region, a `prime` that is not one; W052: no cell in the window.
- Lean (2026-12-07, §5.7): `∀ x : G, (∃ m : ℕ, p ^ m • x = 0) → p ^ e • x = 0`, under `∀ p : ℕ, p.Prime → p ≠ 2 →`
  for `odd` (without `p ≠ 2` for `all`), quantified over the region like a vanishing rule. An unnamed bound over a family of
  bases (2026-12-18) is `∃ N : ℕ, 0 < N ∧ ∀ (k : Type*) [Field k] …, N • 𝟙 F = 0` for the sheaf `F` of the cell, with the
  indices outside: the base is quantified after the number. Over one fixed base it has no statement (skip category `exponent`).
- **Unnamed bound** (2026-12-05). Some sources prove the groups of a region torsion with a bound they do not name
  (Ananyevskiy–Elmanto–Röndigs–Yakerson: one $N(m,w)$, the same for every field, kills $\pi_{s,w}(\mathbb{1})[1/e]$
  for $m,w\geq1$). Such a rule writes `exponent: {bound: unnamed, depends_on: [m, w]}`: no `power`, no single prime
  (`prime` absent or `all`); `depends_on` names coordinates of the atlas kind. The drawer says "some N, depending only
  on m, w (the same for every base), kills the group". **E056**: a value in the region, on a base the rule applies to,
  with a free, $\mathbb{Z}_p$, ℓ-adic or $\mathbb{Q}$ summand. Opaque summands are not checked. Unlike $p^e$, the check
  runs whatever the localizations: completing, rationalizing or inverting a prime keeps a torsion group torsion (or
  makes it 0), and $\mathbb{Z}[1/e]$ is still not torsion. E050: `depends_on` naming no coordinate, or on a rule with a
  power. A later Lean rendering: `∃ N, 0 < N ∧ ∀ x, N • x = 0`.

#### 2.4.2 Direct-sum rules (2026-12-05)

A rule of `kind: direct_sum` says that each cell of its region is the direct sum of other cells of the same atlas
(Mimura–Toda, Theorem 6.5: the Hopf fibrations give $\pi_i(S^n)\cong\pi_{i-1}(S^{n-1})\oplus\pi_i(S^{2n-1})$ for
$n=4,8$).

```yaml
- id: hopf_splitting_s4_s8
  atlas: classical_unstable
  kind: direct_sum
  where: (n == 4 or n == 8) and i >= 1
  summands:                                       # one or more cells (two until 2026-12-24, §13.57); each index an integer or an
    - {target: {n: n - 1}, source: {i: i - 1}}    #   expression in the coordinates of the summed cell
    - {target: {n: 2*n - 1}, source: {i: i}}
  base: {id: integral}
  ...
```

- **Values.** Over each base the rule applies to, a cell of the region that holds no value gets the sum of its
  summands' values, origin `rule_sum` (ranked between `rule_iso` and transport), status and verification the weakest
  of the rule and the summands. Every summand must lie in the window and hold a concrete value there: no `?`, no
  opaque summand, no free text. The values come from the base candidates (entries, tables, families, isomorphism and
  vanishing rules), never from transported or other derived values: one pass. Zero summands drop out.
  Localized summands must share one localization; integral ones are brought to it (§13.11), and the sum is localized.
  No summand is inferred by cancellation, although for finitely generated groups that would be valid.
- **Checks.** A cell of the region that holds a value is compared with the sum: **W065** where they differ,
  **W066** where they cannot be compared. E050 for `summands` missing or on another kind, a summand without the
  kind's indices, an expression that does not compile; W052 for a region without a cell in the window.
- **Display.** The rule page shows the isomorphism over the index names and how many cells it fills; the drawer
  names the origin "direct-sum rule" and the summed cells.
- **Lean** (2026-12-07, §5.7): `Nonempty (G ≃+ G₁ × G₂)` over the region, with `Additive` of mathlib's homotopy groups
  (no `≃*` needed: `Additive` of a group is an additive group, commutative or not). A summand with index
  $i-1$ takes `[NeZero (i-1)]`, so the cell $i=1$ (a sum with $\pi_0$) drops out.
- The case $n=2$ ($\pi_i(S^3)\cong\pi_i(S^2)$, $i\geq3$) is not a sum of two cells and is not entered this way.

### 2.5 Realizations, implications, external targets

Replaced on 2026-12-04 by the maps between atlases (§13.2, §13.5): realizations are entries of
`vocabularies.maps`, implications link two cells of two atlases, and `external_targets` are gone
(their values are entries and tables of the classical and stable atlases). The table below still
gives the index transformations; `scripts/atlas/kinds.py` holds them for every map.

The image of a cell under each realization is **computed**, not typed:

| realization | applies when base has | $S^{p,q}\mapsto$ | $\pi_{a,b}(S^{p,q}) \to$ |
|---|---|---|---|
| `complex_betti` | complex embedding | $S^p$ | $\pi_a(S^p)$ (stem $k$) |
| `real_betti` | real embedding | $S^{p-q}$ | $\pi_{a-b}(S^{p-q})$ (stem $m$) |
| `c2_betti` | real embedding | $S^{(p-q)+q\sigma}$ | $\pi^{C_2}_{(a-b)+b\sigma}(S^{(p-q)+q\sigma})$ |
| `etale` | `F_q`, $\ell\ne p$ | $\ell$-complete $S^p$ | $\pi_a(S^p)^\wedge_\ell$ with Frobenius twist $b$ |
| `stabilization` | any | $\Sigma^\infty_{\mathbb{P}^1}$ | $\pi_{k,t}(\mathbb{1})$ |

The author adds only what is known about the induced map (`iso`, `injective`, `surjective`,
`nonzero`, `zero`, `unknown`) and a note. `external_targets` holds the downstream groups that
are referenced (e.g. $\pi_3(S^2)=\mathbb{Z}$, Toda-range values, $\pi_{1,1}(\mathbb{1}) = \mathbf{W}$), each
with its own citation; the projection view (§6.4) is built from these edges.

### 2.6 References

BibTeX-like, plus identifiers that make checking cheap: `authors`, `title`, `year`,
`venue`, `arxiv`, `doi`, `mr`, `zbmath`, `url`. Every `proved` entry needs ≥ 1 citation with a
non-empty `locator` (theorem/proposition number). `/refs/` lists every reference with
backlinks to the entries citing it, and each entry page offers a BibTeX export.

---

## 3. Validation (`scripts/validate_atlas.py`)

### 3.1 Checks

1. **Schema** (`schema/atlas.schema.json`, Draft 2020-12): required keys, enums
   (`status`, `role`, `lean.status`, `level`, `group_kind`, `regime`, `verification.level`,
   `implications[*].map`), id pattern, no unknown keys (`additionalProperties: false`).
2. **Referential integrity**: bases, requirements, techniques, references, maps (schema 1:
   realizations and `external_targets`), `conditional_on`, `derived_from`, `supersedes` all resolve;
   `conditional_on` and `derived_from` graphs are acyclic; ids unique across entries,
   families and rules.
3. **Index sanity**: unstable ⇒ $p\ge q\ge 0$, $a\ge b\ge 0$ (**error**); `group_kind`
   compatible with $a-b$; the `display` window contains every explicit entry.
4. **Status logic**: `conditional` ⇔ non-empty `conditional_on`; `proved` ⇒ citation with
   locator; `open_unknown` ⇒ no `proved` implication with `map: iso`; `value.latex == '?'`
   only for `open_unknown`; a `proved` entry may not be `conditional_on` a `conjecture`.
   A technique's `summary` (text written from its cited sources, with citations and verification) has
   at most 90 words, at most two quotations of at most 15 words each, and a locator on every citation
   (E046): quotations stay short so the sources' text is not reproduced. A **note** (§13.7) has the
   same rules with at most 160 words; an **erratum** (§13.14) quotes at most 15 words at a time, and E048
   checks its sides and its resolution.
5. **Cell consistency** (§2.4): no contradictions between entries, families and rules;
   specialization edges respect requirements; no duplicate cells.
6. **Lean naming** when `lean.status != none`: declaration under `AtlasOfSpheres.<Atlas>.`
   (`AtlasOfSpheres.Unstable.` for the motivic unstable atlas), file path as in §5.2 unless overridden.
7. **LaTeX**: every `latex`, `statement`, `sketch` renders under KaTeX `strict: "error"` with
   the shared macro set (done by the Node build, wired into the same CI job).
8. **Formatting**: `fmt_atlas.py --check` is clean.

### 3.2 CLI contract

```
uv run python scripts/validate_atlas.py data/atlas.yaml schema/atlas.schema.json [--format text|json|github]
```

Exit 0 on pass, 1 on errors, 2 on usage errors; warnings never fail unless `--strict`.
Each finding carries a stable code, file **line number** (ruamel keeps positions), entry id
and field path:
`data/atlas.yaml:212: E030 entries[pi_3_2_of_s_2_1].citations[0].ref: unknown reference 'Morel2021'`.
`--format github` prints `::error file=…,line=…::` annotations for CI.

### 3.3 Tests

pytest with a valid minimal fixture and one mutation of it per finding code
(`tests/test_codes.py`; a test fails if a code in `findings.py` has no mutation), formatter
idempotence, family expansion and cell-resolution goldens on the real atlas, and CLI exit codes.

---

## 4. Browser bundle (`scripts/build_browser_data.py`)

Produces `build/atlas-bundle.json`: references, vocabularies, the expanded cell table
(explicit + family + rule + specialized cells, each with `origin`), implication edges with
computed targets, Lean status (from §5.3 if a Lean audit ran, else from YAML), dataset
version (git SHA, date, `schema_version`, `conventions_version`), and counts for the
coverage bar. Deterministic output (sorted keys, stable order) so it can be diffed.

---

## 5. Lean 4 track

### 5.1 What it is, honestly

Neither mathlib nor TauCeti has $\mathbb{A}^1$-homotopy theory or Milnor–Witt $K$-theory
(2026-12-07: TauCeti has the Nisnevich topology, Milnor $K$-theory, the Grothendieck–Witt and Witt
rings of a field, but no sheaves of them on smooth schemes; the abelian Nisnevich sheaves on smooth schemes
are defined here since 2026-12-10, below). The Lean files therefore began with
**opaque placeholders** in `AtlasOfSpheres/Core.lean` (axioms that only named a notion) and stated each atlas entry against them, proof `sorry`.
**Since 2026-12-16 none is left:** every notion of a statement is a definition, on mathlib and TauCeti or built here. Dated passages below
that speak of a placeholder describe the state of their day; `lean/README.md` lists the files. The value of the track is:

- a **typed statement registry** that stays in sync with the YAML;
- a **roadmap**: `mathlib_targets` aggregated into `/lean/` ("GW ring: needed by 23
  entries; Nisnevich topology: 41; …"), which is where real formalization would start.

`lean.status: proved` is unreachable while a statement or its proof mentions an axiom of our own;
the audit enforces that.

The classical atlases are the exception (2026-12-07): their objects are real definitions in the
non-generated `AtlasOfSpheres/TauCeti.lean`, mathlib's homotopy groups of the unit spheres
(`SpherePi`, based at TauCeti's north pole), TauCeti's stable stems (`StableStem`) and the
stabilization between them (`stabClassical`, the map of `stab_classical`; of the other atlas maps,
`stab_c2`, `fixed_points_c2_unstable`, `fixed_points_c2_stable`, `stab_motivic` and `completion` are real
definitions too, and since 2026-12-15 the realizations, so no map is a placeholder any more). What TauCeti proves is proved in the human-owned regions of the stubs,
with helper lemmas in that file; the audit (§5.3) reports these as proved.

A bound such as `nonzero` says less than an item about one particular class. For $\theta_6$ (entry
`classical_stable_pi_126_theta6`, `lean.statement`, 2026-12-22) the statement is
`∃ x : StableStem 126, ¬ StableStem.AdamsFiltrationAtLeast 2 3 x`: some element does not have mod 2 Adams filtration at least 3
(`Theory/Classical/AdamsFiltration.lean`, by factorization through maps that are zero on mod $p$ homology). That this is the survival
of $h_6^2$ is an argument in words in that file, not checked by Lean; the framed manifolds and the Kervaire invariant are not in the
statement. The other items whose statement says less than their text are listed in `research/lean-weaker-statements.md`.

The unstable C₂ atlas followed on 2026-12-10, in the non-generated `AtlasOfSpheres/Theory/Equivariant/Equivariant.lean`. For
any group `G`, the based `G`-maps `Y → X` form a subspace of `C(Y, X)` (`BasedEquivariantMaps`, the fixed
points of the based mapping space), and `EquivariantHomotopyGroup` is mathlib's `HomotopyGroup` of it: by
the exponential law the `G`-homotopy classes of based `G`-maps `S^N ∧ Y → X`. `C₂` is `ℤˣ`; the
representation sphere `S^{m+nσ}` is the unit sphere of `ℝ^{nσ} ⊕ ℝ^{m+1}` (`RepSphere m n`) with `-1`
acting on the sign coordinates and the base point the last basis vector, so its fixed points are
TauCeti's `Sᵐ` and its underlying space is TauCeti's `Sⁿ⁺ᵐ`, base points matching (homeomorphisms in the
file). Then `C2Pi p q a b = π_{a-b}(Map_*(S^{bσ}, S^{(p-q)+qσ})^{C₂}) = π^{C₂}_{a,b}(S^{p,q})`, a group
for `a - b ≥ 1` and only a pointed set for `a = b`; the fixed-point map `c2FixedPoints` (the map of
`fixed_points_c2_unstable`) evaluates at the south pole of `S^{bσ}`, whose fixed points are
`S⁰ = {pt, southPole}`, and reads the result in `(S^{p,q})^{C₂} ≅ S^{p-q}`; for `a - b ≥ 1` it is a
homomorphism (`c2FixedPointsHom`). `AtlasOfSpheres/Theory/Equivariant/EquivariantSmash.lean` proves that `C2Pi` is what its
name says, without `sorry` and on the standard axioms only: for any group `G`, a smash map `Iᴺ × Y → W`
(onto `W`, collapsing exactly `∂Iᴺ × Y ∪ Iᴺ × {y₀}`, injective off it) gives
`π_N(Map_*(Y, X)^G) ≃ π₀(Map_*(W, X)^G)` (the exponential law); the cube smash map `Iᴺ × S^{bσ} → S^{N+bσ}` is
TauCeti's cube map `Iᴺ → Sᴺ` followed by the case `S^{N+0σ} ∧ S^{0+bσ}` of the smash of representation spheres
(`cubeSmashMap_apply`), which `AtlasOfSpheres/Theory/Equivariant/RepSphereSmash.lean` defines for all of them; together `c2PiEquiv : C2Pi p q a b ≃ [S^{a,b},
S^{p,q}]^{C₂}_*`, the path components of the space of based `C₂`-maps. `AtlasOfSpheres/Theory/Equivariant/EquivariantHomotopy.lean`
completes it, on the same terms: paths of based `G`-maps are based `G`-homotopies (by currying, for `W` locally
compact), so `c2PiEquivClasses : C2Pi p q a b ≃ [S^{a,b}, S^{p,q}]^{C₂}_*`, the `C₂`-homotopy classes; the group law
of `C2Pi` (mathlib's concatenation along a cube coordinate) is the pinch sum along any of the `a - b` trivial
coordinates of `S^{a,b}` (`pinchAt_apply`, `c2PiEquivClasses_symm_mul`); and the underlying map
`c2Underlying : π^{C₂}_{a,b}(S^{p,q}) → πₐ(Sᵖ)` (for `q ≤ p`, `b ≤ a`; a homomorphism `c2UnderlyingHom` for `a > b`)
forgets the action, `(t, s) ↦ γ t (κ s)` with `κ` TauCeti's cube map `Iᵇ → Sᵇ`, reindexed to `Iᵃ`; it is defined
for the identification `Iᵃ/∂Iᵃ ≅ S^{a,b}` these cube maps give, which fixes its sign. No map rule uses it yet.
`AtlasOfSpheres/Theory/Equivariant/RepSphereSmash.lean` proves `S^{m+nσ} ∧ S^{m'+n'σ} ≅ S^{(m+m')+(n+n')σ}` for all representation
spheres, a homeomorphism from TauCeti's pointed quotient by the wedge (`RepSphere.smashHomeomorph`; one formula in
stereographic coordinates, `(x, y) ↦ s⁻¹(s x, s y)`, that commutes with every sign change), and
`AtlasOfSpheres/Theory/Equivariant/EquivariantSuspension.lean` defines with it the two suspensions: the trivial one `c2Suspension : π^{C₂}_{a,b}(S^{p,q}) → π^{C₂}_{a+1,b}(S^{p+1,q})`,
`(t, s) ↦ [γ t, κ s]` with `κ : I → S¹` TauCeti's cube map and the suspension coordinate last, and the sign one
`c2SignSuspension : π^{C₂}_{a,b}(S^{p,q}) → π^{C₂}_{a+1,b+1}(S^{p+1,q+1})`, `f ↦ f ∧ id_{S^σ}` (`smashRight`); both
homomorphisms for `a > b` (`c2SuspensionHom`, `c2SignSuspensionHom`). `AtlasOfSpheres/Theory/Equivariant/EquivariantStable.lean`
defines the stable stems with them, replacing the placeholder: `C2StablePi s w = colim_n π^{C₂}_{A+2n,B+n}(S^{P+2n,Q+n})`
under the `ρ`-suspension (`c2RhoSuspensionHom`, trivial then sign), for all integers `s`, `w`, with `A - P = s`,
`B - Q = w` (`c2StableStart_stem`) and `A - B ≥ 2`, so every term is abelian; a colimit in `AddCommGrpCat`, like
`StableStem`. The multiples of `ρ` are cofinal among the representations, so this is
`colim_V [S^{s,w} ∧ S^V, S^V]^{C₂}_*` in Dugger–Isaksen's indexing (`S^{p,q}` with `p - q` trivial and `q` sign
coordinates, `π_{s,w} = [S^{s,w}, S^{0,0}]`, their §1.2), the one of all four `c2_stable` tables. The 176 table cells
and the vanishing rule of the `c2_stable` atlas mention no placeholder since. Not yet formalized: that the colimit does
not depend on the start, the comparison of the suspensions with TauCeti's under the underlying map, the equivariant
Freudenthal theorem, and the underlying map of the stable stems (the fixed-point map is real since 2026-12-11,
`EquivariantFixedPoints.lean`, below). The stabilization
`stab_c2` is real: `c2Stab p q a b s w : C2Pi p q a b → C2StablePi s w` (`s = a - p`, `w = b - q`) suspends `k` times
trivially and `l` times by the sign into the `(p + q)`-th term of the sequence and includes it into the colimit, a
function because `π^{C₂}_{a,a}(S^{p,q})` is only a pointed set; the order of the suspension coordinates is a
convention, which the bijectivity and surjectivity the two Freudenthal rules state do not see. Every unstable C₂
statement is placeholder-free since.

The sheaves of the motivic atlases followed on 2026-12-10, in the non-generated
`AtlasOfSpheres/Theory/Motivic/SmoothNisnevich.lean`: `AbSheaf k` is the category of sheaves of abelian groups (`AddCommGrpCat`) on
`Sm/k`, mathlib's category of smooth schemes over `Spec k` (`MorphismProperty.Over @Smooth ⊤`, smooth meaning locally
of finite presentation), with the Nisnevich topology restricted from TauCeti's (`nisnevichTopology`, Morel–Voevodsky
§3.1 Definition 1.2) along the forgetful functor; a Nisnevich covering of a smooth scheme consists of smooth schemes,
so this is the usual topology. It is an abelian category because presheaves on it can be sheafified
(`hasSheafify_smNisnevichTopology`): the affine smooth `k`-schemes form an essentially small, `1`-hypercover dense
subsite (affine open covers, whose members have pullbacks in `Sm/k` although `Sm/k` does not have all pullbacks), so
the sheaves on the two sites agree and mathlib's sheafification on the small site carries over. On it are real:
isomorphism (`AbSheaf.Iso`), the sections over `Spec k` (`AbSheaf.sections`, with their group), the direct sum
(`AbSheaf.sum`), `F ⊗ ℤ/n` as the cokernel of `n` (`AbSheaf.modN`), constant sheaves (`AbSheaf.const`, `ZSheaf`), short
exact sequences (`AbSheaf.IsExtension`), the zero sheaf, and, in `AtlasOfSpheres/Theory/Motivic/GmSheaf.lean`, `𝔾ₘ` (`GmSheaf`): TauCeti's
units of the big structure sheaf, restricted to `Sm/k`. The restriction is a sheaf because the forgetful functor is
continuous for the Nisnevich topologies (proved there), so the sections over `U` are the units of `U` by definition, over
`Spec k` they are `kˣ`. Until 2026-12-16 the restriction was sheafified; that sheaf is kept as `GmSheafified`, with the
isomorphism `gmSheafIsoSheafified`. Not yet formalized: that `Sm/k` of finite type (Morel–Voevodsky's choice) gives the same
sheaves. `AbSheafOn S` is the same for any scheme `S`; `AbSheaf k`
is `AbSheafOn (Spec k)` for a commutative ring `k`, so the bases ℤ and ℤ_(p) are covered.

The motivic spaces and spheres followed the same day, in `AtlasOfSpheres/Theory/Motivic/MotivicSpace.lean`: a pointed space over `S`
is a pointed simplicial presheaf on `Sm/S` (`MotSpaceOn S`, functors into TauCeti's pointed simplicial sets; `MotSpace k`
for `S = Spec k`), the objects of Morel–Voevodsky's unstable theory (they use simplicial sheaves, with the same homotopy
theory). The sphere `S^{p,q} = S^{p-q}_s ∧ 𝔾_m^{∧q}` (`MotSphere`) is the simplicial sphere `(S¹)^{∧(p-q)}` as a
constant presheaf, smashed objectwise with `q` copies of the presheaf represented by TauCeti's `𝔾_{m,S}`, pointed at
`1`; `𝔾_{m,S}` is the base change of `Spec ℤ[t, t⁻¹]` along `S ⟶ Spec ℤ`, so every sphere is pulled back from `Spec ℤ`,
and it is smooth by TauCeti's smoothness of diagonalizable group schemes. The homotopy sheaves of groups are defined
since 2026-12-10 (the sixth step below); the weak equivalences and the homotopy category are not. `KMW`, `KM`, `GW`,
`WittSheaf`, … stay placeholders (`UnstablePiSet` is a definition since 2026-12-11, the twelfth part below); the stable sheaf `StablePi` is a definition since 2026-12-10
(the seventh part below). The simplicial spheres are the smash powers of the circle `Δ[1]/∂Δ[1]` in the universe of
`S` (`PtSSet.sphere`, `PointedCircle.lean`, Konrad 2026-12-10; before, the universe lift of TauCeti's spheres), so
that the structure maps of the sphere spectrum are associativity isomorphisms.

`MotSpace k` lives on Morel–Voevodsky's site, the smooth separated `k`-schemes of finite type (2026-12-10,
`AtlasOfSpheres/Theory/Motivic/SmFtSite.lean`): `SmFtSite S`, the smooth `S`-schemes with quasi-compact and separated total space (the
smooth separated `S`-schemes of finite type when `S` is quasi-compact and separated; separated since 2026-12-15, Konrad,
because the realizations need Hausdorff spaces of complex points), is essentially small, the first thing the small object argument behind
any model structure or localization needs. The proof covers a gap of mathlib, which has essential smallness only for
affine schemes: quasi-compact schemes locally of finite type over any `X` form a `u`-small family up to isomorphism,
since each is glued from finitely many affine schemes of TauCeti's small family of affine schemes of finite type over
`X`, along `u`-small gluing data. `MotSphere k p q` is the sphere on `Sm/k` restricted to this site
(`MotSpaceOn.restrictFt`); `MotSpaceOn S` on all of `Sm/S` stays for any base. The sheaves (`AbSheaf k`) are still on
all of `Sm/k`; that the two sites have the same sheaves is not formalized.

The third step towards a real `π_{a,b}` is the set `J` for the small object argument (2026-12-10,
`AtlasOfSpheres/Theory/Motivic/MotivicFibrant.lean`, `motivicJ`, pointed `motivicJPointed`): on simplicial presheaves on `SmFtSite S`,
the horn inclusions `F_U Λ[n+1, i] ⟶ F_U Δ[n+1]` (`F_U K = K ⊗ y U`, the left adjoint of evaluation at `U`) and, for each map the motivic localization inverts (`y ∅` under
the empty presheaf, the double mapping cylinder of an elementary distinguished square over `y X`, `y (U × 𝔸¹) ⟶ y U`),
the pushout products of its mapping cylinder inclusion with `∂Δ[n] ⟶ Δ[n]` (Hirschhorn 4.2.1). Its injective objects
are the motivically fibrant presheaves (Hirschhorn 3.4.1, 4.2.4, with the motivic model structure as the left Bousfield
localization of the projective one at those maps: Dugger–Hollander–Isaksen, Blander); this rests on the literature and
is not formalized. `J` is not claimed to generate the trivial cofibrations. Since 2026-12-10 these maps are the
generating maps (`motivicJBase`), and `J` (`motivicJ`) also has their left Kan extensions along the powers of
`𝔾_m × −` (`SPsh.genGm`; the left Kan extension is `A ↦ A × y 𝔾_m`). Those are the generating maps over `𝔾_m^k × U`
(a horn over `U` goes to the horn over `𝔾_m × U`, a localizing map to the localizing map of `𝔾_m × ∅`, of the square
`𝔾_m × D`, of `𝔾_m × U × 𝔸¹ ⟶ 𝔾_m × U`), so the injective objects are the same; neither statement is formalized, and
neither is used. The reason: `J` is then closed under the left adjoint of `Y ↦ Y(𝔾_m × −)`, so `Y(𝔾_m × −)` is
motivically fibrant when `Y` is, by the adjunction alone (`SPsh.IsMotivicFibrant.gmShift`).

The fourth step is the fibrant replacement (2026-12-10, same file). `J` is a set: it is indexed by a small category
of representatives of the site (mathlib's small model; the squares are an open of a representative and an étale map
from a representative), and that the maps over all of the site have the same injective objects is not formalized. The
small object argument applies (`HasSmallObjectArgument (motivicJ S)`): simplicial presheaves on an essentially small
category are locally presentable, so the domains of a small set of maps are `κ`-presentable for one regular `κ`; the
cardinal is not `ℵ₀`, since no finiteness of the domains is proved. It gives the functor `SPsh.fibrantReplacement`
with a natural `X ⟶ R X`, where `R X` is motivically fibrant (`SPsh.IsMotivicFibrant`) and `X ⟶ R X` is a retract of
a transfinite composition of pushouts of coproducts of maps in `J`.

The fifth step (2026-12-10, same file): a motivically fibrant presheaf is objectwise a Kan complex
(`SPsh.IsMotivicFibrant.kanComplex`; by the adjunction of evaluation, a lift against a horn generator is a horn filler in
`X(U)`), so the values of the fibrant replacement have homotopy groups.

The sixth step (2026-12-10, `AtlasOfSpheres/Theory/Motivic/MotivicHomotopy.lean`): the homotopy sheaves `π_{a,b}(X)` for
`a ≥ b + 1`, so `UnstablePiGrp` and `UnstablePi` are definitions and no longer placeholders. With `s = a − b ≥ 1` and
`w = b`: the presheaf of groups `V ↦ π_s(R X(V))` (TauCeti's simplicial homotopy groups of the values of the fibrant
replacement of the underlying presheaf of `X`, at the image of its base point; `SPsh.piGrp`); `𝔾_m`-loops `w` times,
each as the kernel of the restriction `P(𝔾_m × V) ⟶ P(V)` along the unit section (`gmLoops`, with the functor
`𝔾_m × −` on the site and `𝔾_m` affine over the base for quasi-compactness); then the Nisnevich sheafification on the
affine smooth schemes, carried to `Sm/S` by the equivalence of the sheaves on the two sites (`grpSheafify`; groups
have colimits as a coreflective subcategory of monoids). It has no `sorry` and only the standard axioms. That this is
Morel's sheaf of `[S^{a−b} ∧ 𝔾_m^{∧b} ∧ V₊, X]` rests on statements that are not formalized: `R X` is a fibrant
replacement in the motivic model structure of the literature (noetherian base of finite Krull dimension); the cofibre
sequence `V₊ ⟶ (𝔾_m × V)₊ ⟶ 𝔾_m ∧ V₊` is split, so for `s ≥ 1` the homotopy groups of the `𝔾_m`-loops are those
kernels; the sheaves on the site of finite type and on all of `Sm/S` agree. Two limits of the definition:

- The abelian level (`UnstablePi`, `a ≥ b + 2`) is the sheaf of the abelianizations of those groups
  (`motivicPiAb`). The groups `π_s`, `s ≥ 2`, are abelian by Eckmann–Hilton, so this is the same sheaf. TauCeti's
  homotopy groups do not have that theorem; it is proved in `ForTauCeti/AlgebraicTopology/KanComplex/Commutative.lean` (2026-12-15, the thirtieth part below).
- The set level (`UnstablePiSet`, `a = b`) is not given by this construction: for `π₀` the kernel formula is wrong
  (away from the base component the map on `π₁` need not be surjective), so it needs the pointed mapping space
  itself. It is defined that way since 2026-12-11 (the twelfth part below).

Functoriality in `X` at the sheaf level and the comparison with the abelian level are not built.

The stable sheaf `π_{s,w}(𝟙)` (`StablePi`, a definition since 2026-12-10, the seventh part below) is the colimit of
`π_{s+2n, w+n}(S^{2n,n})` along the `P¹`-suspension, as `C2StablePi` is built in `EquivariantStable.lean`; the degrees
start where `s − w + n ≥ 2`, so the set level is not needed. The suspension map
`π_{a,b}(E) ⟶ π_{a+2,b+1}(E')` of a map `S¹ ∧ E ∧ 𝔾_m ⟶ E'` needs an extension of `E ⟶ Ω^{2,1} R E'` to `R E`, so a
model of `Ω^{2,1} R E'` that is motivically fibrant: the loops of the homotopy fibre of `R E'(𝔾_m × −) ⟶ R E'`. Its
first part is done (2026-12-10, `AtlasOfSpheres/Theory/Motivic/MotivicCotensor.lean`): for a map `p` with the right lifting property
against `J` and a monomorphism `i : K ⟶ L` of simplicial sets, the corner map of the objectwise cotensors
`X^L ⟶ X^K ×_{Y^K} Y^L` has it too (`SPsh.rlp_cotensor_π`), so for a motivically fibrant `Y` the restriction
`Y^{Δ[1]} ⟶ Y^{∂Δ[1]}` has it (the path object, with `Y^{∂Δ[1]} = Y × Y`; its fibres, the loop objects, are then
motivically fibrant by base change, which is not yet stated in Lean). The proof goes through the generators: a horn
generator reduces to mathlib's corner-map theorem for Kan fibrations at each `U`; a generator from a localizing map
reduces, by the associativity and symmetry of the pushout product and the adjunctions of the internal hom and of global
sections, to the fact that the boundary inclusions detect the lifting property against all monomorphisms of simplicial
sets. Simplicial presheaves are monoidal closed for this, by transport from the small model of the site. The second
part (2026-12-10, `MotivicFibrant.lean`): `Y(𝔾_m × −)` is motivically fibrant when `Y` is
(`SPsh.rlp_gmShift`). This is by construction of `J`, which is closed under the left Kan extension along `𝔾_m × −`
(above); the other way, with `J` over the representatives only, needs that the generating maps over all of the site
have the same injective objects and that the left Kan extension of a generating map is one, both with isomorphisms of
homotopy pushouts to build, and is left out. The cotensor theorem holds for the larger `J` (an extended generating
map lifts against the corner map of `p` when the generating map lifts against the corner map of `p(𝔾_m^k × −)`).
The third part (2026-12-10, `AtlasOfSpheres/Theory/Motivic/MotivicLoops.lean`): the loop object `Ω^{2,1} Z` of a pointed space
`Z`, motivically fibrant when `Z` is (`MotSpaceFtOn.isMotivicFibrant_loopsP1`). It is objectwise TauCeti's pointed
mapping simplicial set `Map_*(K, −)`, so that TauCeti's fibration sequences apply to the values:
`Z ↦ Map_*(K, Z(−))` (`MotSpaceFtOn.mapsFrom`) is the fibre of `Z^K ⟶ Z^{Δ[0]}` over the base point, so fibrant by
the cotensor theorem and base change, and the restriction along a based monomorphism `K ⟶ L` has the right lifting
property against `J`. The homotopy fibre of the restriction `Z(𝔾_m × −) ⟶ Z` along the unit section
(`MotSpaceFtOn.gmHomotopyFiber`) is the pullback of the based paths `Map_*(Δ[1], Z) ⟶ Map_*(∂Δ[1], Z)` along
`Z(𝔾_m × −) ⟶ Z ⟶ Map_*(∂Δ[1], Z)`, the second map `z ↦ (0 ↦ z, 1 ↦ *)`; the restriction itself is not a fibration,
so the strict fibre is not the right object. `Ω^{2,1} Z` is `Map_*(S¹, −)` of it.
The fourth part (2026-12-10, `AtlasOfSpheres/Theory/Motivic/MotivicSuspension.lean`, with `PointedZero.lean`): for a map
`σ : (S¹ ∧ E) ∧ 𝔾_m ⟶ E'` of pointed spaces, a map of pointed spaces `R E ⟶ Ω^{2,1} R E'`
(`MotSpaceFtOn.suspensionLift`). The fibrant replacement of a pointed space is that of the underlying presheaf,
pointed by the image of the base point. The adjoint of a map `A ∧ 𝔾_m ⟶ Z` is `A ⟶ Z(𝔾_m × −)`, over `V` the map
`a ↦ σ(pr^* a ∧ t)` with `t` the tautological section of `𝔾_m` over `𝔾_m × V` (`MotSpaceFtOn.gmAdjoint`); it
restricts to the base point along the unit section, so with the constant path it is a map to the homotopy fibre, and
TauCeti's adjunction `S¹ ∧ − ⊣ Map_*(S¹, −)` objectwise makes it `E ⟶ Ω^{2,1} Z` (`MotSpaceFtOn.loopsP1Adjoint`).
`E ⟶ R E` lifts against the `J`-fibrations, so the map `E ⟶ Ω^{2,1} R E'` extends to `R E`; the extension is a choice;
two choices agree on homotopy groups (the eighth part below).
The fifth part (2026-12-10, `ForTauCeti/AlgebraicTopology/KanComplex/Fibration.lean`, `PointedPaths.lean`, `MotivicLoopsPi.lean`): for a fibrant pointed
space `Z`, a map of presheaves of groups `π_{n+1}(Ω^{2,1} Z) ⟶ ker(π_{n+2} Z(𝔾_m × −) ⟶ π_{n+2} Z)`
(`MotSpaceFtOn.loopsP1PiMap`). On a pointed Kan complex `K`, the path fibration `Map_*(Δ[1], K) ⟶ Map_*(∂Δ[1], K)`
has a total space with trivial homotopy groups (the vertex `1` of `Δ[1]` is anodyne), so the connecting map of
TauCeti's long exact sequence is an isomorphism `π_{n+2}(Map_*(∂Δ[1], K)) ≃ π_{n+1}(Ω K)` onto the fibre, natural in
`K` (the connecting map is natural: `SSet.KanComplex.δ_natural`); restriction along `Δ[1] ⟶ S¹` maps `Map_*(S¹, K)` to that
fibre, and evaluation at the vertex `0` maps `Map_*(∂Δ[1], K)` to `K`; together `π_{n+1}(Map_*(S¹, K)) ⟶ π_{n+2}(K)`
(`PtSSet.loopPi`). `π` of the homotopy fibre of `Z(𝔾_m × −) ⟶ Z` lands in the kernel because the composite to
`Map_*(∂Δ[1], Z(V))` factors through the based paths. The circle is `Δ[1]/∂Δ[1]` as a pushout in every universe
(`PtSSet.circle`); the spheres of `MotSphere` are its smash powers since the seventh part. That the two maps are
isomorphisms is the ninth part.
The sixth part (2026-12-10, `MotivicSuspensionMap.lean`): the suspension map `π_{a,b}(E) ⟶ π_{a+2,b+1}(E')` of a
map `σ : (S¹ ∧ E) ∧ 𝔾_m ⟶ E'`, on the presheaves of groups before sheafification
(`MotSpaceFtOn.motivicSuspension σ n w : motivicPiPresheaf E n w ⟶ motivicPiPresheaf E' (n+1) (w+1)`): `π_{n+1}` of
`R E ⟶ Ω^{2,1} R E'`, then the map of the fifth part, then `w`-fold `𝔾_m`-loops (`gmLoops` on maps).
The seventh part (2026-12-10, `MotivicStable.lean`): `StablePi k s w` is a definition, `motivicStablePi S s w` for
`S = Spec k`. The structure map `(S¹ ∧ S^{d+q,q}) ∧ 𝔾_m ⟶ S^{d+q+2,q+1}` is the associativity of the smash product
(`MotSpaceFtOn.sphereStructureMap`, on `motSphereFt S d q = S^d_s ∧ 𝔾_m^{∧q}`); the sequence of presheaves of groups
`π_{s+2n,w+n}(S^{2n,n})`, `n ≥ N = max(−w, w − s + 2, 0)`, runs along its suspension maps (`stablePiSequence`); it is
abelianized and sheafified termwise (`abSheafifyFunctor`; the terms are commutative already, the thirtieth part), and the colimit is taken in the Nisnevich sheaves of abelian groups on `Sm/S`. Not formalized, and what
the definition rests on beyond the unstable sheaves: that the colimit is the homotopy sheaf of the sphere spectrum in
`SH(S)` (spectra and `SH(S)`: the tenth part) and does not depend on the start. (That the two maps of the fifth part are
isomorphisms: the ninth part.)
The eighth part (2026-12-11, `ForTauCeti/AlgebraicTopology/KanComplex/PathHomotopy.lean`, `MotivicLiftUnique.lean`): the suspension map does not depend on the
chosen extension `R E ⟶ Ω^{2,1} R E'` (`MotSpaceFtOn.motivicSuspension_eq_of_lift`). Two maps `B ⟶ Y` to a motivically
fibrant presheaf that agree along a map `A ⟶ B` with the left lifting property against the `J`-fibrations are the ends
of a map `B ⟶ Y^{Δ[1]}` that is constant on `A` (`SPsh.exists_path_of_comp_eq`): a lift against the path object
`Y^{Δ[1]} ⟶ Y^{∂Δ[1]}` of the first part. The base point of `R E` comes from `E`, so the path is constant there, and
two maps of Kan complexes joined by such a path agree on `π_{n+1}` (`SSet.KanComplex.π_map_eq_of_path`): the end
`Fun(Δ[1], X) ⟶ Fun(Δ[0], X)` at a vertex is a trivial fibration, so injective on `π_{n+1}` by the long exact sequence,
and both ends are retractions of the constant paths.
The ninth part (2026-12-11, `PointedLoops.lean`, `MotivicLoopsPi.lean`, `ForTauCeti/AlgebraicTopology/KanComplex/Fibration.lean`): the two maps of the fifth
part are isomorphisms, so `π_{n+1+w,w}(Ω^{2,1} Z) ≅ π_{n+2+(w+1),w+1}(Z)` on the presheaves of groups for fibrant `Z`
(`MotSpaceFtOn.loopsP1PiIso`), and the suspension map of the sixth part is the map that `R E ⟶ Ω^{2,1} R E'` induces
on `π_{n+1+w,w}`, followed by that isomorphism (`MotSpaceFtOn.motivicSuspension_eq_comp_loopsP1PiIso`): the suspension
map `[S^{a,b}, E] ⟶ [S^{a,b} ∧ S¹ ∧ 𝔾_m, E']` in its adjoint form. `Map_*(S¹, K)` is the fibre of the path fibration
(`PtSSet.loopToFiber_fiberToLoop`, `fiberToLoop_loopToFiber`): the circle is a pushout of `Δ[1]` along `∂Δ[1] ⟶ Δ[0]`,
the product with `T` preserves it, so a family `T ⟶ Fun(Δ[1], X)` of paths whose ends are one family of points is a
family of maps from the circle (`CircleAux.circleDesc`); hence `π_{n+1}(Map_*(S¹, K)) ≃ π_{n+2}(K)` for a Kan complex `K`
(`PtSSet.loopPi_circle_bijective`). The homotopy fibre `F(V)` of `Z(𝔾_m × V) ⟶ Z(V)` is the base change of the path
fibration of `Z(V)`, whose total space has trivial homotopy groups, and the restriction has the section of the
projection `𝔾_m × V ⟶ V`; by the two long exact sequences, `π_{m+1}(F(V))` maps bijectively onto the kernel of
`π_{m+1} Z(𝔾_m × V) ⟶ π_{m+1} Z(V)` (`MotSpaceFtOn.gmFiberPiMap_app_bijective`;
`SSet.KanComplex.exists_π_map_eq_of_isPullback`, `π_map_injective_of_isPullback`). Reading the map as the suspension map of
the literature still rests on what the unstable sheaves rest on (homotopy classes as the homotopy groups of the
fibrant replacement; the homotopy fibre as the derived `𝔾_m`-loops): no homotopy category is formalized.
The tenth part (2026-12-11, `MotivicNaturality.lean`, `MotivicSpectrum.lean`): spectra. `MotSpectrumOn S` is the
category of `S¹ ∧ 𝔾_m`-spectra of pointed motivic spaces (sequences `E_n` with maps `(S¹ ∧ E_n) ∧ 𝔾_m ⟶ E_{n+1}`; maps
commute with them), `MotSpectrumOn.stablePi E s w = colim_n π_{s+2n,w+n}(E_n)` its homotopy sheaf, with the start and
the colimit of the seventh part, `MotSpectrumOn.sphere S` the sphere spectrum, and `StablePi` is its homotopy sheaf by
definition (`motivicStablePi_eq_stablePi_sphere`); `SequentialSpectrum.suspension X` is the suspension spectrum of a
pointed space. `π_{s,w}` is a functor on spectra (`MotSpectrumOn.stablePiFunctor`): the presheaves behind `π_{a,b}`
are functorial in the pointed space (`MotSpaceFtOn.motivicPiPresheafMap`, by the functorial fibrant replacement), and
the suspension map is natural (`MotSpaceFtOn.motivicSuspension_natural`). For the latter, the adjoint
`E ⟶ Ω^{2,1} Z` is natural in `E` and `Z` and so is `π_{n+1}(Ω^{2,1} Z) ≅ ker(…)`; the two extensions
`R E ⟶ Ω^{2,1} R F'` that the square compares agree after `E ⟶ R E`, so on homotopy groups by the eighth part.
`MotSpectrumOn.piIsomorphisms S` are the maps inducing isomorphisms of all `π_{s,w}`, and `SH(S)` is defined as the
localization of the spectra at them (`MotSpectrumOn.SH S`, mathlib's localization; Konrad, 2026-12-11). The homotopy
sheaves descend to `SH(S)` (`SH.stablePi s w : SH S ⥤ AbSheafOn S`), `StablePi` is the homotopy sheaf of its sphere
(`SH.stablePi_sphere`), and a map of spectra is an isomorphism in `SH(S)` exactly when it is a
`π_{*,*}`-isomorphism (`isIso_toSH_map_iff`). That this is the `SH(S)` of the literature rests on the statement that
the stable equivalences of `ℙ¹`-spectra are the `π_{*,*}`-isomorphisms (Jardine, *Motivic symmetric spectra*; not
checked against a locator, not formalized: no model structure on the spectra). Not formalized: small hom-sets, the
structure of `SH(S)` (triangulated, monoidal, `Σ^{s,w}`), and `π_{s,w}(E) = [Σ^{s,w} 𝟙, E]` in it.

The eleventh part (2026-12-11, `MotivicStabilization.lean`): the stabilization, the atlas map `stab_motivic`. The
sequence of the seventh part runs through the spheres `S^{2n,n}` only, so a sphere `S^{p,q}` reaches it by suspending
with `S¹` alone or with `𝔾_m` alone. `MotSpaceFtOn.circleSuspension σ` (for `σ : S¹ ∧ E ⟶ E'`) is the map that an
extension `R E ⟶ Ω R E'` of the adjoint induces, followed by `π_{n+1}(Ω W) ≅ π_{n+2}(W)`;
`MotSpaceFtOn.gmSuspension σ` (for `σ : E ∧ 𝔾_m ⟶ E'`) the map that an extension `R E ⟶ hofib(R E'(𝔾_m × −) ⟶ R E')`
induces, followed by the isomorphism onto the kernel; both isomorphisms are the ninth part's. The `ℙ¹`-suspension map
of `(φ ▷ 𝔾_m) ≫ ψ` is the first followed by the second (`motivicSuspension_eq_circle_comp_gm`, by the eighth part), in
particular for the structure maps of the spheres (`motivicSuspension_sphereStructureMap`).
`motivicStabilization S d q n b s w : π_{n+1+b,b}(S^{d+q,q}) ⟶ π_{s,w}(𝟙)` (`s − w = n + 1 − d`, `w = b − q`) suspends
`M − d` times by `S¹`, then `M − q` times by `𝔾_m`, to the term of `S^{2M,M}` in the sequence of `π_{s,w}` (`M` the
maximum of the start, `d` and `q`), sheafifies and includes it into the colimit; `motivicStab k p q a b s w` of
`Core.lean` is its map on the sections over `Spec k`, for `a ≥ b + 2` (the abelian level), and the generator states
`stab_motivic` rules with it. Not formalized: that the stabilization does not depend on `M` (needs that the two
suspensions commute), a map out of the group level `a = b + 1`, and any statement about it. The
other maps: the completion is the twenty-ninth part, the unstable realizations the thirty-first, the stable ones the
thirty-second.

The twelfth part (2026-12-11, `MotivicHomotopySet.lean`, `MotivicPoint.lean`): the set level. `UnstablePiSet k X a b`
(`a ≥ b`) is `motivicPiSet X (a − b) b`, the Nisnevich sheaf of sets of `V ↦ π_n((Ω_{𝔾_m}^w R X)(V))`: the derived
`𝔾_m`-loops of the fibrant replacement (`MotSpaceFtOn.gmLoopSpace`, the homotopy fibre of the third part, `w` times),
then TauCeti's pointed homotopy classes of the values, for `n = 0` the connected components. No kernel formula enters,
so `a = b` is covered. For `a ≥ b + 1` it is the underlying sheaf of sets of the group level
(`motivicPiGrpToSetIso`, `unstablePiGrp_toSet_iso` in `Core.lean`, proved): the homotopy groups of the derived loops
are the iterated kernels by the ninth part (`MotSpaceFtOn.gmLoopSpacePiIso`), and sheafification commutes with the
underlying sets (`grpSheafifyToSetIso`, by mathlib's `PreservesSheafification`; the underlying sheaf of sets of a
sheaf of groups on the large site is built by hand, the forgetful functor being corepresented by `ℤ`). The base point
of the sheaf is not recorded. On maps (`MotivicSuspensionSet.lean`, 2026-12-18): the sheaf of sets is a functor of
`X` (`motivicPiSetMap`, with identities and composition), and the suspension by `𝔾_m` is defined on it in every degree `n ≥ 0`
(`MotSpaceFtOn.gmSuspensionSet`, `sphereGmSuspensionSet`); in positive degree it is the suspension of the groups on
the underlying sets (`MotSpaceFtOn.gmSuspensionSet_succ`, proved). Not formalized: the comparison with the abelian
level. Since 2026-12-20 the simplicial suspension in degree `n = 0` is defined (`MotivicSuspensionSetZero.lean`, on
`π_0(Map_*(S¹, K)) ≃ π_1(K)`, `PointedLoopsZero.lean`, and the exchange of the loops with the homotopy fibre,
`PointedLoopsExchange.lean`), and with it the stabilization out of the sheaf of sets in every degree
(`motivicStabilizationSet`, `MotivicStabilizationSet.lean`; `motivicStabSet k p q a b s w` in `Core.lean`, a function
on the sections over `Spec k`), so `abh_p1_freudenthal_iso` is stated on its whole range. Not formalized: that the
degree-`0` piece agrees with the suspension of the groups one degree up. Complex realization out of the sheaf of sets
in every degree is `complexUnstableSet` (`ComplexRealizationSet.lean`; `motivicComplexSet` in `Core.lean`, a function
on the sections over `Spec ℂ`), so `abh_quadrics_complex_realization_onto` is stated too: in degree `0` the derived
`𝔾_m`-loops of the sphere's `Map(T(-), S^p)` go to its loops (`Realization.fibreToLoops`), and `π_0` of a singular
simplicial set is the set of path components (`TopCat.toSSetPiZero`). Not formalized: that for `a ≥ b + 2` it is
`complexUnstable` on the underlying sets.
A first value (`MotivicPoint.lean`): the homotopy sheaves of the point. `R pt` is not the point, but its identity and
the constant map agree on `pt`, so on homotopy groups by the eighth part: `π_{n+1}(R pt(V))` is trivial
(`MotSpaceFtOn.piGrp_fibrantReplacement_point_eq_one`), hence the presheaves behind `π_{a,b}(pt)`, `a ≥ b + 1`, are
trivial (`motivicPiPresheaf_point_eq_one`, `subsingleton_motivicPiSetPresheaf_point`) and the abelian sheaf is zero
(`isZero_motivicPiAb_point`). Not proved: `a = b` for the point (connected components), and the triviality of its
sheaves of groups and of sets as sheaves.

The thirteenth part (2026-12-11, `MilnorSymbols.lean`): the sheaf of Milnor symbols, which is not `KM`.
`KMSymbols k n` is the Nisnevich sheafification of `U ↦ K^M_n(Γ(U, 𝒪_U))` on `Sm/k`, with TauCeti's Milnor K-theory of
a commutative ring (Kerz 2009, Definition 2.1, there for the Zariski topology); in degree 0 it is `ZSheaf` and in
degree 1 `GmSheaf` (`kmSymbolsZeroIso`, `kmSymbolsOneIso`, proved). `KM` stays a placeholder: it is to be Morel's
unramified sheaf, with the comparison from `KMSymbols` as a theorem (`research/archive/lean-k-theory-sheaves.md` §4). Proved
on rings, as the reason: a local ring with residue field `𝔽₂` has no two units with sum 1
(`IsLocalRing.add_ne_one_of_card_residueField_eq_two`), so its Milnor K-theory is the tensor algebra of its units
(`milnorK_mk_bijective`); and for a ring `R` with a homomorphism to the dual numbers `𝔽₂[ε]` and a unit `a` with
non-zero `ε`-part, `{a, a}` is a non-zero element of `K^M_2(R)` that vanishes in `K^M_2` of every field of
characteristic 2 under `R` (`exists_mem_degree_two_ne_zero_map_eq_zero`; for `𝔽₂[t, (1+t)⁻¹]` and `𝔽₂(t)`:
`exists_symbol_affineLine_ne_zero_map_eq_zero`). Not formalized: the stalks of `KMSymbols`, hence that the symbol is
non-zero in the sheaf; any unramified sheaf.

The fourteenth part (2026-12-11, `MilnorUnramified.lean`; since 2026-12-16 an instance of the general theory of the
twenty-third part): Milnor K-theory with its unramified classes, Morel's data (D1) to (D3) of §1.1. For a valuation `v`
on a field, `milnorUnramified v n` is the subgroup of `K^M_n(F)` of the classes with residue zero (TauCeti's
`Valuation.milnorResidue`): all of it in degree 0, the units of the valuation ring in degree 1
(`degreeOneEquiv_mem_milnorUnramified_iff`); it contains the image of `K^M_n(R)` for a ring whose units have order
zero (`degreeMap_mem_milnorUnramified`), is preserved along an extension of valuations, whatever the ramification
index (`degreeMap_algebraMap_mem_milnorUnramified_of_hasExtension`, by TauCeti's ramification formula), and descends
along an extension of index one whose map on the Milnor K-theory of the residue fields is injective
(`mem_milnorUnramified_of_degreeMap_algebraMap_mem`). On it the specialization to the residue field does not depend
on the uniformizer (`milnorSpecialization_eq_of_mem_milnorUnramified`; (D3)), and (A3)(ii) and (A3)(i) hold
(`milnorSpecialization_map_of_forall_le_one`, `milnorSpecialization_map_algebraMap_of_mem_milnorUnramified`).
`milnorTheory n : UnramifiedTheory` collects the properties that the sheaf needs. `(milnorTheory n).sections X` is
the group of the families of classes in `K^M_n(κ(η))` over the generic points `η` of the components of `X`, with
residue zero at every point below whose local ring is a discrete valuation ring (`mem_sections_milnorTheory_iff`).
The symbols of global units are such sections (`symbolToSections`), compatibly with the restriction
(`milnorSymbolsToUnramified`). Not formalized: that the map from the symbols is an isomorphism on local rings.

The fifteenth part (2026-12-11, `MilnorPointwise.lean`): Milnor symbols up to pointwise vanishing, its own object
and not the definition of `KM`, which stays Morel's sheaf (Konrad, 2026-12-11; `research/archive/lean-k-theory-sheaves.md`
§3.1 (M4)). `milnorVanishing X n` is the subgroup of
`K^M_n(Γ(X, 𝒪_X))` of the classes that are zero in `K^M_n` of the residue field of every point;
`milnorPointwisePresheaf n` is the quotient, a presheaf on all schemes and all morphisms because evaluation at a
point is natural (`degreeMap_appTop_mem_milnorVanishing`); `KMPointwise k n` is its Nisnevich sheafification on
`Sm/k`, and `kmSymbolsToPointwise k n : KMSymbols k n ⟶ KMPointwise k n` is an epimorphism
(`epi_kmSymbolsToPointwise`). On every scheme the map from the symbols factors as `pointwiseToUnramified`
into `(milnorTheory n).sections X`, compatibly with restriction (`sectionsMap_pointwiseToUnramified`). The symbol
`{a, a}` of a unit vanishes at every point when the residue fields have characteristic 2
(`ofUnit_mul_self_mem_milnorVanishing`). For a ring inside the valuation ring of a discrete valuation, a class that
is zero in `K^M_*` of the field is zero in `K^M_*` of the residue field (`map_residue_comp_eq_zero`, by the
specialization). Not formalized: that on a regular local ring the classes that vanish at every point are those that
vanish in the fraction field (the induction on the dimension with this step); that the image of `K^M_n(A)` in `K^M_n(F)` is the group of
unramified classes (Kerz 2010, Theorem 13 and Proposition 10 (8)); degrees 0 and 1 as `ZSheaf` and `GmSheaf`.

The sixteenth part (2026-12-11; `CodimOnePoints.lean` since 2026-12-16): the points of codimension at most one, without
K-theory. A point `y` whose local ring is a discrete valuation ring (`IsDVRPoint`) has exactly one proper
generization `η` (`IsDVRPoint.exists_generization`, `IsDVRPoint.generization_unique`), and `κ(η)` is the fraction
field of `𝒪_{X,y}` with the valuation `generizationValuation`; `MinimalPoint` are the points without proper
generization. `KeepsCodimLEOnePoints f`: the morphism sends generic points of components to such points, and a point
with a discrete valuation ring to one of the two kinds; flat morphisms to a scheme with regular local rings do
(`keepsCodimLEOnePoints_of_flat`). Along an étale morphism a point over a generic point whose local ring is a domain
is a generic point (`coheight_eq_zero_of_etale`), and a point over a point with a discrete valuation ring has one,
where its local ring is a domain (`isDVRPoint_of_etale`).

The seventeenth and eighteenth part (2026-12-11; `SmFlatSite.lean` since 2026-12-16): the site. `SmFlat S` are the
smooth `S`-schemes with the flat `S`-morphisms. `smFlatNisnevichCoverage S` is the coverage on it of the families
whose underlying morphisms form a Nisnevich covering (TauCeti's `IsNisnevichCovering`), `smFlatNisnevichTopology S`
its topology; the fibre product of a member with a flat morphism is an object of `SmFlat S` with flat projections
(`SmFlat.pullbackObj`). `isSheafFor_coyoneda_of_existsUnique` is the sheaf condition of a presheaf of abelian groups
on elements. `FlatAbSheaf k` are the Nisnevich sheaves of abelian groups on it over a field, with
`FlatAbSheaf.sections` over `Spec k`.

The nineteenth part (2026-12-11; general since 2026-12-14, `MorelSpecializationSections.lean`): specialization in
codimension one, for every `SpecializationTheory` `S`. At a point `y` with a discrete valuation ring,
`S.specializationAt hy h hne` has values in `S.obj κ(y)`; `S.valueAt y hy` is the value of a section at a point of
codimension at most one, compatible with the restriction (`valueAt_sectionsMap`). For the symbols of Milnor K-theory
it is the evaluation (`valueAt_milnorSymbolSection`, `MorelSheafSmKTheory.lean`).

The twentieth part (2026-12-11, `MilnorKM.lean`; Konrad's decision): `KM` is a definition. `KM k n :
FlatAbSheaf k`, for a field `k` and an integer `n`, is `(milnorTheory n).sheaf k` for `n ≥ 0` (Morel's Proposition
1.8 for Milnor K-theory; until 2026-12-16 the same sheaf under the name `unramifiedMilnorSheaf k n`) and the zero
sheaf for `n < 0`. `KM.sectionsEquiv k n : (KM k n).sections ≃+
MilnorK.degree k n`. The atlas's sheaf `KM` is rendered as `(KM k n).sections` where a value over the field is
meant, and as `KMSm k n : AbSheaf k` (the extension to all morphisms, Morel's Theorem 1.11) where a sheaf on all
morphisms is meant (`SHEAF_SECTIONS_LEAN`, `SHEAF_LEAN` in `scripts/atlas/lean_terms.py`). `KMSm` was a placeholder until
2026-12-14; its restriction to the flat morphisms is `KM` (`restrictFlatKMSmIso`).

The twenty-first part (2026-12-11, `MilnorComparison.lean`): the comparison from the sheaf of symbols.
`flatToSm S : SmFlat S ⥤ SmSite S` is cocontinuous for the two Nisnevich topologies; `AbSheaf.restrictFlat k :
AbSheaf k ⥤ FlatAbSheaf k` restricts a sheaf to the flat morphisms; `kmSymbolsToKM k n :
(AbSheaf.restrictFlat k).obj (KMSymbols k n) ⟶ KM k n` is the only map of sheaves that sends the class of a
symbol of global units to its unramified class. `SymbolsLocallyBijective k n : Prop` states the Gersten theorem
in the form needed (Kerz 2009 over infinite fields; not proved, not assumed), and `isIso_kmSymbolsToKM_iff`
proves that the comparison is an isomorphism exactly when it holds. General tools of the file: `extension` (a
locally bijective map of presheaves of abelian groups has the universal property of the sheafification towards
sheaves, on a site without sheafification) and the instance that sheafification on the smooth Nisnevich site
is locally bijective.

The twenty-second part (2026-12-11, `MilnorWitt.lean`, `MilnorWittResidue.lean`): Milnor–Witt K-theory of fields,
the first layer of `KMW`. `MilnorWittK R` is the ring of Morel's Definition 2.1 (generators `sym u`, `eta`; four
relations), for a commutative ring so that `MilnorWittK.map` exists; `form`, `hyp`, `eps` are $\langle a\rangle$,
$h$, $\varepsilon$; `MilnorWittK.degree R n` is $K^{MW}_n(R)$ for $n\in\mathbb{Z}$, the subgroup generated by the
monomials $\eta^m[u_1]\cdots[u_r]$ with $r-m=n$ (directness of the sum is not proved and not used);
`MilnorWittK.twist` is the sign involution. `SerreExt D` is Serre's extension $A[\xi]$, $\xi a=\sigma(a)\xi$,
$\xi^2=e\xi$, of a ring with a datum `SerreDatum` (TauCeti's `SerreAlgebra` is the case of Milnor K-theory).
`milnorWittTheta v π hπ : MilnorWittK F →+* SerreExt (serreDatum κ(v))` is Serre's map of Morel's Lemma 2.16,
`milnorWittResidue` and `milnorWittSpecialization` its two components; `MilnorWittK.qInt R n` is $n_\varepsilon$.
`milnorWittResidue_map_algebraMap` is his Lemma 2.19, $\partial_w^s(\alpha|_E)=(\partial_v^\pi\alpha)|_{\kappa(w)}
\cdot\partial_w^s[\pi]$, for any extension of valuations. `milnorWittUnramified v n` are the classes with residue
zero, with the three properties the sheaf construction needs: classes from a field on which the valuation is
trivial are unramified; unramified classes stay unramified along extensions of valuations; they descend along
extensions of index one with injective map on the Milnor–Witt K-theory of the residue fields.

The twenty-third part (2026-12-11, `UnramifiedSheaf.lean`, `MilnorWittSheaf.lean`): `KMW` is a definition.
`UnramifiedTheory` is a functor `obj`, `map` from fields to abelian groups with a subgroup `unramified v` for
every valuation with values in $\mathbb{Z}$ and three properties (`map_mem_of_ord_eq_zero`, `map_mem`,
`descent`); for a theory `T`, `T.sections X`, `T.sectionsMap`, `T.presheaf k`, `T.isSheaf_presheaf` (Morel's
Proposition 1.8), `T.sheaf k : FlatAbSheaf k` and `T.sectionsEquiv k : (T.sheaf k).sections ≃+ T.obj k`. Maps of
theories give maps of the sheaves (`sheafHom`, `sheafCongr`). Milnor K-theory is an instance since 2026-12-16
(`milnorTheory n`). `milnorWittTheory n` is the theory of $K^{MW}_n$, `KMW k n := (milnorWittTheory n).sheaf k`
for a field $k$ and every integer $n$, and
`KMW.sectionsEquiv k n : (KMW k n).sections ≃+ MilnorWittK.degree k n`. In the atlas's statements the sheaf
$\mathbf{K}^{MW}_n$ is rendered as `(KMW k n).sections` where the sections over the field are meant, and as
`KMWSm k n : AbSheaf k` (the extension to all morphisms, a placeholder until 2026-12-14) where a sheaf on all
morphisms is meant (`SHEAF_LEAN`, `SHEAF_SECTIONS_LEAN` in `scripts/atlas/lean_terms.py`).

The twenty-fourth part (2026-12-11, `MilnorWittForms.lean`, `WittSheaves.lean`): `GW k := KMW k 0` and
`WittSheaf k := KMW k (-1)` for a field $k$, with `GW.sectionsEquiv k : (GW k).sections ≃+ WittGrothendieckRing k`
and `WittSheaf.sectionsEquiv k : (WittSheaf k).sections ≃+ WittRing k` when 2 is invertible in $k$. They rest on
`MilnorWittK.gwEquivDegreeZero` and `MilnorWittK.wittEquivDegreeNeg` (Morel's Lemma 2.10): the map
`gwToMW`, $\langle a\rangle\mapsto1+\eta[a]$, exists by Witt's chain theorem (TauCeti's
`RegularFormClass.liftDiagonal`) and the relations of Morel's Lemma 2.9 in $K^{MW}_0$ (`form_add_form`); it is
injective because `toWitt` ($\eta\mapsto1$, $[a]\mapsto\langle a\rangle-1$) and `rank` recover the Witt class and
the rank; its image is $K^{MW}_0(F)$ because that group is generated by the $\langle a\rangle$
(`degree_zero_eq_forms`), and $K^{MW}_{-n}(F)=\eta^nK^{MW}_0(F)$ (`mem_degree_neg_iff`). In the atlas's statements
$\mathbf{GW}$ and $\mathbf{W}$ are rendered as `(GW k).sections` and `(WittSheaf k).sections` where the sections
over a field are meant, and as the placeholders `GWSm k`, `WittSheafSm k : AbSheaf k` where a sheaf on all
morphisms is meant or the base is not a field (`NOT_A_FIELD` in `scripts/atlas/lean_terms.py`). No link between the
placeholders and the definitions is stated.

The twenty-fifth part (2026-12-11, `MilnorImproved.lean`): improved Milnor K-theory (Gabber; Kerz 2010), its own
object beside `KM`, `KMSymbols` and `KMPointwise`. `unitContent σ A` is the submonoid of the polynomials in the
variables `σ` whose coefficients generate the unit ideal, `RatRing σ A` the localization $A(t_i,i\in\sigma)$,
functorial in $A$ and in injective maps of the variables; `improvedMilnorK A n` is the kernel of
$K^M_n(A(t))\to K^M_n(A(t_1,t_2))$, the difference of $t\mapsto t_1$ and $t\mapsto t_2$, with
`milnorKToImproved A n` from $K^M_n(A)$; `KMImproved k n : AbSheaf k` is the Nisnevich sheafification of
$U\mapsto\hat K^M_n(\Gamma(U,\mathcal{O}))$ and `kmSymbolsToImproved k n : KMSymbols k n ⟶ KMImproved k n`.
The comparison is the `Prop` `ImprovedIsUnramified k n`: an isomorphism of the restriction of `KMImproved k n`
to the flat morphisms with `KM k n` that is compatible with the maps from the sheaf of symbols (Kerz 2010,
Proposition 10 (8) with (4)); it is neither proved nor assumed, and no map from `KMImproved` to `KM` is
constructed.

The twenty-sixth part (2026-12-14, `MilnorWittGrading.lean`, `MilnorWittToMilnor.lean`,
`MilnorWittComparison.lean`): the map from Milnor–Witt to Milnor K-theory. For every commutative ring `R`:
`MilnorWittK.isInternal_degree`, the ring $K^{MW}_*(R)$ is the direct sum of the groups `degree R n`, $n\in\mathbb{Z}$
(by `gradeHom`, the ring homomorphism to the Laurent polynomials with $[a]\mapsto[a]T$, $\eta\mapsto\eta T^{-1}$);
`MilnorWittK.toMilnor R : MilnorWittK R →+* MilnorK R` with $[a]\mapsto\{a\}$, $\eta\mapsto0$, surjective, with
kernel the multiples of $\eta$ (`toMilnor_eq_zero_iff`; Morel's Remark 2.2), and in degree $n\ge0$
`degreeToMilnor R n` with kernel $\eta K^{MW}_{n+1}(R)$. For a field with a discrete valuation: the residue of
`MilnorWittResidue.lean` lowers the degree by one (`milnorWittResidue_mem_degree`) and goes to TauCeti's residue
of Milnor K-theory under `toMilnor` (`toMilnor_milnorWittResidue`). `kmwToKM k n : KMW k n ⟶ KM k n` is the map
of sheaves on the flat morphisms given by `degreeToMilnor` at the generic points, zero for $n<0$; over
$\operatorname{Spec}k$ it is `degreeToMilnor k n` under the two `sectionsEquiv` (`KM.sectionsEquiv_kmwToKM`).
That it is an epimorphism of sheaves with kernel $\eta\,\mathbf{K}^{MW}_{n+1}$ is not stated.

The twenty-seventh part (2026-12-14, `QuillenK.lean`): Quillen's K-groups, the first step toward `GWSheaf`.
TauCeti has Quillen's category `Q(E)` of an exact category, the classifying space of a category and the
homotopy groups; `QuillenK E n` is $K_n(E)=\pi_{n+1}(BQ(E),[0])$, a group, abelian for $n\ge1$.
`QuillenK.map hF n` is the map of an exact functor (the map of $BQ(F)$, then the change of base point along
the edge of $F0\cong0$), with `map_id`, `map_comp`, and `map_congr`: naturally isomorphic exact functors induce
the same map, so a pseudofunctor into exact categories gives a functor into groups. They rest on
`classifyingPiMap`, the map $\pi_N(BA,[a])\to\pi_N(BB,[b])$ of a functor $\Phi$ and an arrow $\Phi a\to b$, and
on the fact that `Q(E)` has at most one arrow into the zero object. That $K_0(E)$ is the Grothendieck group
(Quillen's Theorem 1) is the `Prop` `QuillenK.ZeroIsGrothendieckGroup`, neither proved nor assumed. No axiom is
used for the Q-construction or for hermitian K-theory (Konrad, 2026-12-14: definitions, not axioms).
`KRing.lean`: `KRing R n` is $K_n(R)$, `QuillenK` of TauCeti's exact category of finitely generated projective
modules, for every ring; `KRing.map f n` by extension of scalars; `KRing.map_id` and `KRing.map_comp` for
commutative rings, where extension of scalars is a pseudofunctor and `map_congr` turns its isomorphisms into
equalities; `KRing.functor n`, $K_{n+1}$ from the commutative rings to the abelian groups.

The twenty-eighth part (2026-12-15): hermitian K-theory after Schlichting (arXiv:1209.0848v3), and with it the
definitions `GWSheaf`, `KSpSheaf`, `TprimeSheaf`, `FSheaf`. `WaldhausenS.lean` and `HermitianR.lean` have the
simplicial categories $wS_\bullet$ and $(w\mathcal R_\bullet)_h$ of a category with conflations, weak equivalences
and duality, `GrothendieckWittSpace.lean` the homotopy fibre of the map between their realizations and its homotopy
groups. `SimplicialCategoryPi.lean` and `HomotopyFibrePi.lean` make these groups functorial although form
functors move the base point: they use the homotopy pullback over the space of zero objects, which is
equivalent to the fibre. `GrothendieckWittHigher.lean` has `gwSheaf S j n` for all integers: $n\ge2$ from the space;
$n=1$ as $\pi_2$ of the next space of the spectrum (Konrad, 2026-12-15; the comparison with $\pi_1$ is the `Prop`
`GW1Comparison`); $n=0$ the Grothendieck–Witt group; $n<0$ the Witt group $W^{[j-n]}$ (Konrad, 2026-12-15).
`AsokFaselSheaves.lean`: $\mathbf T'_{2n+2}$ is the cokernel of
$\pi_{2n+1}(\mathrm{Sp}_{2n+2})\to\pi_{2n+1}(\mathrm{Sp}_{2n+2}/\mathrm{Sp}_{2n})$ (Asok–Fasel, arXiv:1204.0770, §3) and
$\mathbf F_{2n+1}$ that of $\pi_{2n}(\mathrm{SL}_{2n+1}/\mathrm{Sp}_{2n})\to\pi_{2n}(\mathrm{SL}_{2n+1}/\mathrm{SL}_{2n})$
(arXiv:1209.5631v4, proof of Theorem 4.3.1), so neither needs a map from $\mathbf{GW}$ to Milnor K-theory. `DualQuasiIso.lean` proves that the duality on bounded
complexes of vector bundles preserves quasi-isomorphisms.

The twenty-ninth part (2026-12-15, `BousfieldKan.lean`): the completed spheres of the étale atlas, after Bousfield and Kan
(LNM 304, Ch. I, 2.1, 3.3, 4.1, 4.2). `completion R X` is the total space of the cosimplicial resolution of a simplicial
set `X` by the triple of affine `R`-combinations, `EtalePi ℓ n i` the homotopy group of the realization of
`completion (ZMod ℓ) (Sing Sⁿ)`, additively written, and `etaleCompletion` the map of `completion`, through TauCeti's
comparison of the homotopy groups of `Sing X` and `X`. The generator states étale cells with `[NeZero i]`, like
classical ones. Not formalized: that the completion is a Kan complex, the cosimplicial identities of the resolution
(the total space is defined by cofaces and codegeneracies), and the étale homotopy type of schemes.

The thirtieth part (2026-12-15, `ForTauCeti/AlgebraicTopology/KanComplex/Commutative.lean`, `EtaMotivic.lean`): `EtaPeriodicPi k m` is a definition,
`etaPeriodicPi S m` for `S = Spec k`. On a presheaf `P` of commutative groups, multiplication by `η` is the homomorphism
`P_{-1} ⟶ P_{-2}`, `x ↦ μ^*x - p₁^*x - p₂^*x` (`etaMap`), for the multiplication `μ` and the projections of
`𝔾_m × 𝔾_m`, `P_{-1}` being `gmLoops P`. On the presheaves behind `π_{a,b}(X)` it acts in the outermost
`𝔾_m`-coordinate (`motivicEta`, `π_{a,b} ⟶ π_{a+1,b+1}` for `b ≥ 1`, `a ≥ b + 2`); it is natural in `X` and commutes
with the suspension maps (`motivicSuspension_motivicEta`), both proved. The sheaf is the colimit of
`π_{m+M+w,w}(S^{2M,M})`, `w = 2j + 1`, `M = N + j`, along the suspension followed by `η`: the diagonal of the double
sequence behind `colim_j π_{m+j,j}(𝟙)`. Commutativity is `SSet.KanComplex.π.mul_comm'`: `π_n` of a Kan complex is commutative
for `n ≥ 2`, by horn fillings. The route is the atlas's own. Not formalized: that `etaMap` is the multiplication by the
Hopf map (the Hopf construction, up to a sign that does not change the colimit), that the colimit is the homotopy sheaf of
`𝟙[η⁻¹]` in `SH(S)`, and that the diagonal computes the double colimit.

The thirty-first part (2026-12-15, `RealizationMaps.lean` and the files it imports): the unstable realizations.
`motivicComplex p q a b : (UnstablePi ℂ S^{p,q} a b).sections →+ π_a(S^p)` and `motivicReal`, `motivicRealGrp` to
`π_{a-b}(S^{p-q})`, at the abelian level and (real only) at the level of groups, are definitions. The presheaf
`Map(T(-), K)` of equivariant maps from the complex points with complex conjugation (or trivial action) to a pointed space
`K` is motivically fibrant (`MappingPresheaf.lean`, `PointsRealization.lean`), `𝔾_m`-loops of it go to loops of `K` along a loop in the points
of `𝔾_m` (`RealizationLoops.lean`), and `S^{d+q,q}` maps to it for `K = S^{d+qσ}` (`SphereRealization.lean`). Over a field the
sections of the homotopy sheaf are those of the presheaf (`BaseSections.lean`). The real map is the `C₂`-equivariant one
followed by the fixed points. Not formalized: the realization as a functor on the homotopy category and that these are the
maps it induces (the signs that come from the order of the loop coordinates included), naturality, and any statement
about the maps. The compatibility with the suspensions is the next part.

The thirty-second part (2026-12-15, `StableRealization.lean`, `StableC2Realization.lean` and the files they import): the
stable realizations. `motivicComplexStable s w : (StablePi ℂ s w).sections →+ StableStem s` and
`motivicC2Stable s w : (StablePi ℝ s w).sections →+ C2StablePi s w` are definitions, and with them the placeholder
`AtlasMap` is gone. Both are maps out of the colimit along the `ℙ¹`-suspension: on the sections over a field,
homomorphisms on the presheaves of the sequence that are compatible with its maps give one on the colimit of the sheaves
(`colimSectionsHom`). On a term the map is that of the thirty-first part, with the loop and simplicial coordinates in
another order (`spherePi`). Proved: the suspension by `S¹` goes to the topological suspension by a trivial coordinate
(`spherePi_circleSuspension`), the one by `𝔾_m` to the suspension by the loop in the points of `𝔾_m`
(`spherePi_gmSuspension`). For the complex map both are then TauCeti's suspension of the spheres up to the order of the
coordinates (`sphereVal_suspension`). For `C₂` they are the trivial suspension on the nose (`c2Val_circle`) and the sign
suspension up to homotopy (`c2Val_sign`): the two collapses of the cube `I^{w+1}` to `S^{(w+1)σ}` differ by a based
equivariant map that is nowhere antipodal to the identity, and the great arcs are an equivariant homotopy
(`EquivariantArc.lean`). The sequence of `C2StablePi s w` starts at a multiple of `ρ` since then, at the same sphere as the
motivic one (`c2StableStart`), so that terms go to terms; another start gives the same colimit. Not formalized: that the
maps come from functors on the stable homotopy categories, that they commute with the unstable realizations and the
stabilizations (for the complex map this holds only up to a sign that depends on the degree, by the order of the
coordinates), and any statement about them.

The thirty-third part (2026-12-15, `SpectrumColimits.lean`, `EffectiveCover.lean`): the effective cover of a motivic
spectrum, `MotSpectrumOn.effectiveCover S`, for every `S¹ ∧ 𝔾_m`-spectrum over every base. The spectra have all small
colimits, level by level, and the `n`-th space has a left adjoint, the free spectrum `F_n`. Every pointed motivic space
is presentable, so the small object argument applies to every small set of maps `F_n f`. It is used twice: for the
level-fibrant replacement `E ⟶ E^{lf}`, and for `0 ⟶ f₀E ⟶ E^{lf}` with the cells
`F_n(𝔾_m^{∧n} ∧ (U × ∂Δ^k)₊) ⟶ F_n(𝔾_m^{∧n} ∧ (U × Δ^k)₊)`. Proved are the two lifting properties that the
construction gives. That it is the effective cover of Voevodsky's slice filtration is argued in the file and not
formalized. `PiF0KQ` is its case for `𝐊𝐐` (the next part).

The thirty-fourth part (2026-12-16, `HermitianKSpectrum.lean` and the files it imports): the hermitian K-theory spectrum
`KQ S : MotSpectrumOn S`, and with it `PiF0KQ k s w`, the last placeholder, as `π_{s,w}` of `effectiveCover` of `KQ`. A
presheaf needs strict functoriality, so the `n`-th space uses bounded complexes of free modules with a coded basis
(`BasedFreeModules.lean`: base change applies a ring homomorphism to matrices) with the duality `Hom(-, R[n])`, not all
complexes of vector bundles: `U ↦ GW^{[n]}(𝒪(U)[Δ^•])`, on the algebraic simplices, with the subspace of the contractible
complexes collapsed to the base point. The structure map `(S¹ ∧ KQ_n) ∧ 𝔾_m ⟶ KQ_{n+1}` is the product with the Bott
element: a simplex of `S¹ = Δ[1]/∂Δ[1]` and a unit `a` give a function `f` on the algebraic simplex, the path from `a` to
`1`, and the map tensors with the symmetric form of degree one on `[𝒪 —f→ 𝒪]` (`BottForm.lean`). Where `f` is a unit this
complex is contractible, so the map is based; that is proved, and so is that everything is strictly functorial
(`StrictFormFunctors.lean`, `FreeBaseChange.lean`, `FreeGWSpaces.lean`). Not formalized, argued in the header: that this is
the `𝐊𝐐` of the literature where `2` is invertible (free and perfect complexes agree Nisnevich locally, the algebraic
simplices are an `𝔸¹`-equivalence, the collapsed space is contractible, the form is the Bott element of `ℙ¹`).

The fixed points of the stable `C₂` stems (2026-12-11, `EquivariantFixedPoints.lean`): the atlas map
`fixed_points_c2_stable` is `c2StableFixedPoints s w : C2StablePi s w →+ StableStem (s - w)`, on a term
`π^{C₂}_{a,b}(S^{p,q})` of the stabilizing sequence the unstable fixed points `c2FixedPoints` to `π_{a-b}(S^{p-q})`
followed by the classical stabilization `stabClassical`. It is a map out of the colimit by three proved statements.
The sign suspension does not change the fixed points (`c2FixedPoints_c2SignSuspension`: in the stereographic
coordinates of the smash map, `x ↦ x ∧ southPole` is the identity on the trivial coordinates). The fixed points of the
trivial suspension are TauCeti's suspension of the fixed points (`c2FixedPoints_c2Suspension`): the two
representatives differ (the smash map `S^m ∧ S¹ → S^{m+1}` is stereographic, TauCeti's `σ : Sⁿ × I → Sⁿ⁺¹` goes
through the cube), but their coordinates have the same signs and they collapse the same points, so they are nowhere
antipodal and homotopic along great arcs (`sphere_homotopicRel_of_ne_neg`). And `stabClassical` does not see the
suspension for spheres of dimension `≥ 2` in degrees `≥ 2` (`stabClassical_sphereSuspensionHom`). The sequence may
start with fixed points `S⁰` or `S¹`, so the legs of the cocone go through two further `ρ`-suspensions; from the term
on where the fixed points are a sphere of dimension `≥ 2` the map is the direct one (`c2StableFixedPoints_ι`). The
generator states `fixed_points_c2_stable` rules with it. Not formalized: that it commutes with `c2Stab` and the
unstable fixed points, that it is the map of the geometric fixed-point functor of spectra, and its
splittings (`fixed_points_split`, `fixed_points_onto_2w`, `fixed_points_split_2w` are stated, not proved).

The first `C₂` proofs (2026-12-16, `EquivariantRange.lean`): `fixed_points_negative`, `c2_stable_negative_vanishing`,
`c2_fixed_points_trivial_source`, `c2_fixed_points_below_underlying`, `c2_fixed_points_underlying_edge`,
`c2_unstable_vanishing`, `c2_unstable_sign_target_vanishing`, as generated. An equivariant map on `S^{(b+1)σ}` is one on the
equator `S^{bσ}` with an extension to one hemisphere, so the restriction lifts cubes relative to their boundary when the
target is connected enough (`EquivariantRestriction.lean`). The restriction is a Hurewicz fibration with fibre `Ω^{b+1}`
of the underlying space, and its exact sequence is there (`EquivariantFibration.lean`); no statement uses it yet.

The homotopy sheaf `π_{a,b}` has the structure its degree `a − b` gives it, so it has three names (2026-12-10):
`UnstablePi` for `a ≥ b + 2` (abelian, `AbSheaf`), `UnstablePiGrp` for `a ≥ b + 1` (groups, `GrpSheaf`, sheaves in
`AddGrpCat`, not necessarily commutative) and `UnstablePiSet` for `a ≥ b` (`SetSheaf`, sheaves of sets; the base point
is forgotten). All three are definitions (the set level since 2026-12-11). Each takes its degree condition as an argument that `omega` proves from the statement's hypotheses, so a
statement at the wrong level does not elaborate. The generator picks the level from the least degree the item allows
(exact for a cell; for a family, rule or map rule the least over the integer points of a sample box that satisfy its
hypotheses) and compares the cell with the underlying sheaf of groups or sets of the value (`AbSheaf.toGrp`,
`AbSheaf.toSet`, real definitions in `SmoothNisnevich.lean`). An extension below the abelian level has no statement. A
map out of a cell that may be a sheaf of sets is a function, stated only as bijective, injective or surjective; the
stabilization and complex realization have one (`motivicStabSet`, `motivicComplexSet`, since 2026-12-20), real
realization not.

### 5.2 Stub generation and sync (`scripts/sync_lean_stubs.py`)

- **File mapping**: `lean/AtlasOfSpheres/Unstable/S_<p>_<q>.lean` for motivic unstable entries; since
  schema 2 one folder per atlas (`ClassicalUnstable/`, `MotivicStable/`, `EtaPeriodic/`, …) with
  `Entries.lean`, `Tables.lean`, `Families.lean`, `Rules.lean`, and the map rules in `Maps.lean`; or `lean.file`.
- **Marker blocks** with an ownership split:
  ```lean
  -- ATLAS-STUB-BEGIN: pi_3_2_of_s_2_1  sha256:<hash of the generated docstring and statement>
  /-- Atlas `pi_3_2_of_s_2_1`: ….
  Status `proved`; verification `citation_checked`; base perfect field $`k` (requires: `char_ne_2`).
  Value: GW. See [the atlas](…). -/
  theorem pi_3_2_of_s_2_1 (k : Type*) [Field k] [PerfectField k] :
      GrpSheaf.Iso (UnstablePiGrp k (MotSphere k 2 1) 3 2) (AbSheaf.toGrp (GW k)) := by
  -- ATLAS-PROOF (human-owned below this line)
    sorry
  -- ATLAS-STUB-END: pi_3_2_of_s_2_1
  ```
  The generator owns docstring and statement; everything after `ATLAS-PROOF` is never
  touched. If the statement must change and the proof is no longer `sorry`, the generator
  refuses unless `--force-statement`.
- **Statements**: generated from `value` for the simple shapes (zero; iso to a named sheaf
  or its sections), otherwise taken from `lean.statement`; an entry whose value is neither
  expressible nor hand-stated must have `lean.status: none` (validator error otherwise).
- **Modes**: `--check` (CI: missing declarations, header hash drift, orphan blocks),
  `--generate` (create files/blocks, update headers), `--status-from-lean` (§5.3).

### 5.3 Proof-status audit

Not by regex. The script runs the program `lean/AxiomAudit.lean` (`lake env lean --run`), which
gives the axioms of every declaration as `#print axioms` would, in one walk with one cache (until
2026-12-21 the script wrote `lean/AtlasAudit.lean` with one `#print axioms` per declaration, which
Lean `v4.38.0-rc1` made take about 45 minutes), and classifies: depends on `sorryAx` ⇒ `stub`/`partial`;
only on `Core.lean` placeholder axioms ⇒ "proved modulo placeholders" (shown, but not
`proved`); only on the standard three axioms ⇒ `proved`. Mismatches with YAML are reported.

### 5.4 Toolchain (loosened 2026-12-07)

Lean's dependency is **TauCeti** (`github.com/TauCetiProject/TauCeti`, Apache-2.0), pinned to one of
its nightly tags `main-YYYY-MM-DD` in `lakefile.toml`; `lean-toolchain` and mathlib follow TauCeti's
pin (`lake-manifest.json` committed, mathlib `inherited`). Before 2026-12-07 the rule was a mathlib
release tag; Konrad loosened it to TauCeti nightlies because TauCeti's toolchain tags lag far behind
its homotopy theory (`research/archive/lean-tauceti-comparison.md`). Nightlies may run on a Lean release
candidate. The tag moves by hand, in a commit of its own, after `lake update` and a full
`lake build` and audit (§5.3); the TauCeti declarations the adapter uses are listed in
`AtlasOfSpheres/TauCeti.lean`.

TauCeti is **built from source**: its own olean fetcher runs unpinned remote code and is not used.
mathlib comes from `lake exe cache get`; CI caches the other packages' builds keyed on
`lake-manifest.json` and `lean-toolchain`, so a new pin costs one TauCeti build (an hour on 2026-12-21). The
packages are several GB, so local work checks `df -h` first and puts them on a larger disk if
needed.

### 5.5 What the site shows of it (2026-12-04)

`scripts/atlas/lean_report.py` computes, from `lean.inventory` (the code that writes the stubs),
`build/lean.json` beside the bundle (build time only, not shipped): every statement with its item,
file, the placeholders it needs and its proof state; every item or table cell without a statement,
with the generator's reason and a category (`lean.SKIP_CATEGORIES`); the placeholders of
`Core.lean` with their doc strings, ranked by the number of statements that need them; the Lean and
mathlib pins. The placeholders a statement needs are the names it mentions, closed under the
placeholders' signatures and group instances: what `#print axioms` reports (equal on all 441
statements of the audit of 2026-12-04). From non-generated Lean files only two things are read:
`Core.lean`'s axioms and doc strings, and the named top-level declarations of the adapter
`TauCeti.lean` as text (2026-12-07), and since 2026-12-22 of `Theory/Classical/AdamsFiltration.lean`
(`lean_report.ADAPTERS`; a further file with names that statements use is added there). Proofs are read from the generator's marker blocks, as text. The
proof state is the audit's classification where §5.3 ran, else what the file holds (`sorry`, edited,
missing); a statement also carries the audit's axioms and the adapter's declarations that it and its
proof use, closed under their own code.

`/lean/` shows the counts (statements, those needing no placeholder, those needing one, skipped by
reason; per atlas and kind, a map rule under the atlas it starts from, or under its target when only the target needs placeholders, 2026-12-07), the placeholders as "what mathlib and TauCeti are missing" (2026-12-07; before: "what mathlib would need") with the items that need
each, per atlas one statement and a collapsed list by item, the map rules' statements, every skipped
item with its reason, the hand-named `mathlib_targets`, the adapter's definitions and lemmas once, as a
glossary (`/lean/#glossary`, "What the names mean": `SpherePi`, `spherePi_one_one`, …), and the toolchain and
checks. Every entry, table, family and rule page has a Lean section with its statement(s) or the reason there is
none; a table's statements, one per value, are on a page of their own, `<table page>/lean/`, and the table links
each value to its cell's statement there (SEO audit 2026-12-07: Lean was 83–96 % of a table page's text). Each
statement shows its proof as the file holds it (never an ellipsis: Konrad read `by …` as "nothing here",
2026-12-07) and above it whether it is proved, with the audited axioms, or "proof not yet formalized" for `sorry`
(the same words on `/lean/` and in a table's Lean column). The names of the adapter are linked in the statements
and proofs to the glossary on `/lean/`; one line under the statements says so (until 2026-12-07 every item page
repeated the definitions it uses, folded). A "proved in Lean" badge links the Lean section, or the value's own
statement on a sphere's or stem's page. The page never calls a statement proved while it depends on a placeholder
or on `sorry`.

### 5.6 Companions (Konrad, 2026-12-07)

A motivic statement is about homotopy sheaves, but the group it names is often one TauCeti defines over a
field. A **companion** states that group on TauCeti's definitions and proves
the value the atlas gives: GW(ℝ) ≅ ℤ², W(ℝ) ≅ ℤ, W(ℂ) ≅ ℤ/2, K₂ᴹ(𝔽_q) = 0. Companions are
non-generated in `lean/AtlasOfSpheres/Companions.lean`, outside the generator. Each one's doc string
ends with a line `Companion of: id, id, …` naming the atlas items it backs. An id that is not an item
with a statement or a skip reason is listed as unknown and not linked; a test fails on any in the
real data.

- The audit (§5.3) prints their axioms too. A companion that is not "proved" fails the audit, since it
  has no business in the file otherwise.
- The site shows each companion on the pages of the items it backs, under the statements, as "the
  value, on TauCeti's definitions", with the file's helper definitions it uses. `/lean/#companions`
  lists them all.
- A companion never proves the atlas statement and never changes its proof status or verification
  level: it shows that the value is the group the atlas writes down, nothing about π.
- A companion backs an item only where its field satisfies the item's hypotheses (W(ℝ) does not back
  `or_eta_periodic_witt`: −1 is not a sum of squares in ℝ).

### 5.7 Localized values, bounds and the remaining rules (2026-12-07)

Konrad's first goal for the Lean track (2026-12-07): every statement the atlas makes stated in Lean, on notions that
are themselves formalized. On the classical side 97 items had no statement; since this section, 1 had none
(`adams_image_of_j_summand`, whose order needs `adams_m` in Lean), and since 2026-12-10, with `adamsM`, none.

- **Localized classical values** (§13.11, §13.20). The cell of an item completed at $p$ (on the item, or on its base,
  as `two_primary`) is `TensorProduct ℤ G ℤ_[p]`; a rationalized one is `TensorProduct ℤ G ℚ`. The groups of spheres
  are finitely generated (Serre), so $G\otimes\mathbb{Z}_p$ is the $p$-completion and, for finite $G$, the $p$-primary
  part. The value is read in the same localization: `Z_p` is `ℤ_[p]`, `Z` becomes `ℤ_[p]` (or `ℚ`), `Q` is `ℚ`, and
  `Z/n` must be a power of $p$ (completed) or absent (rationalized); anything else is no statement (category
  `localized`). `π_i` with a variable `i` takes `[Nontrivial (Fin i)]`, so that mathlib's `HomotopyGroup.commGroup`
  makes the tensor product defined; the cell $i=1$ drops out of such a family. `ℤ_[p]` needs `Fact p.Prime`: mathlib
  has 2 and 3, `Core.lean` the primes up to 19, `lean_terms.py` (`FACT_PRIMES`) lists them. The same holds for the
  stable $C_2$ atlas since 2026-12-17: the stable maps $\{S^V;S^W\}_G$ are finitely generated (Segal 1971, Proposition 5 and the
  sentence after it). Localized items of the other
  atlases stay unstated: their groups are not known to be finitely generated, so $G\otimes\mathbb{Z}_p$ need not be
  their completion. The stem with a number inverted, $\pi^s_m[1/2]$ and $\pi^s_m[1/p]$ for the characteristic $p$, is a symbol
  of values: `TensorProduct ℤ (StableStem m) (Localization.Away (2 : ℤ))`. Localized rules and map rules stay unstated too.
- **Motivic values with the characteristic inverted, or rationalized** (2026-12-18). Inverting a number and rationalizing
  are tensor products, whatever the group: an item of the motivic atlases (stable, unstable, η-periodic) with
  `localization: {kind: inversion}` or `{kind: rationalization}` tensors the cell and the value with
  `Localization.Away (ringExpChar k : ℤ)`, or with `ℚ`. `ringExpChar` is the exponential characteristic, 1 in
  characteristic 0, so that nothing is inverted there. On the level of sections this is `TensorProduct ℤ G A` on both
  sides, on the level of sheaves `AbSheaf.tensor F A`, the sheaf associated to $U\mapsto F(U)\otimes A$
  (`LocalizedSheaves.lean`); the value 0 stays `Unit` or the zero sheaf, and an extension stays one ($A$ is flat). A
  vanishing rule is stated the same way. A bound of the form $A\otimes\mathbb{Q}$ on an integral item bounds the
  rationalized cell: `SurjectsOnto (tensor G ℚ) (tensor A ℚ)`. A completed motivic item is
  not a tensor product (§13.29). Since 2026-12-18 (built; confirmed by Konrad the same day, `research/lean-track-plan.md`) an item of the
  stable motivic atlas completed at a prime $\ell$ is stated on a completion of the sphere: `SphereCompletion k ℓ`
  (`MotivicCompletion.lean`) is an object of $\operatorname{SH}(k)$ with a map from the sphere that has the universal property
  of the localization at $\mathbb{1}/\ell$, the cell is `(CompletedStablePi k S_k s w).sections`, and the statement holds for
  every such completion (that one exists is not proved in Lean). The value is read as a completed one ($\mathbb{Z}$ is
  `ℤ_[ℓ]`, $\mathbb{Z}/n$ needs $n$ a power of $\ell$), a `nonzero` bound is `Nontrivial`, a vanishing rule is stated the
  same way, and a base rule from $\mathbb{C}$ compares the cells of two completions, one over each field. Since 2026-12-19 the same for a completion at $\ell$ and $\eta$:
  `SphereCompletionAtPrimeEta k ℓ` (`MotivicCompletion.lean`) in place of `SphereCompletion k ℓ`, for the value 0 and the comparison
  of two cells (`bbx_alg_closed_eta_from_c`). A quotient
  $A/n$ of a symbol in a completed value is read as it stands (`ModN A n`: $n$ is a power of $\ell$, so the group is the same
  before and after the completion; 2026-12-18). Without a
  statement stay: a completed value in which a symbol stands alone, the completed map rules but one (§13.19; those after a completion at $\ell$
  and $\eta$ too: their target, the completed $C_2$-equivariant stem, has no Lean definition), a value other than 0 completed at
  $\ell$ and $\eta$ ($\pi_{0,0}$ of that completion is not $\mathbb{Z}_\ell$); and the
  rationalization of a sheaf of sets, and of a sheaf of groups with a value other than 0. "Rationally 0" on a sheaf of groups
  is read as `GrpSheaf.IsLocallyTorsion`, every section locally of finite order (decision 36 of `research/lean-track-plan.md`,
  Konrad, 2026-12-19: the present reading until a rationalization of sheaves of groups exists; on abelian sheaves it is
  $F\otimes\mathbb{Q}=0$, proved in `LocallyTorsion.lean`). A localized vanishing rule of the unstable motivic atlas whose range
  also has such cells is cut in the data, one rule per range (decision 35 (b), Konrad, 2026-12-19): where the cells are sheaves of
  abelian groups ($a\geq b+2$), where they are sheaves of groups ($a=b+1$, the docstring marks the reading), and where they are
  sheaves of pointed sets ($a=b$, without a statement); the generator does not split a range by itself. An unstable motivic item completed at a prime $p$ is read narrowly
  (decision 32 (a) of `research/lean-track-plan.md`, Konrad, 2026-12-19; a completion of sheaves may later replace it, with this reading as
  a lemma): `AbSheaf.tensor F ℤ_[p] ≅ AbSheaf.tensor V ℤ_[p]`, and only for a value $V$ that is a finite $p$-group. Since $\mathbb{Z}_{(p)}\to\mathbb{Z}_p$ is faithfully flat this says that $F\otimes\mathbb{Z}_{(p)}$,
  the $p$-primary part of a torsion sheaf, is $V$; it says nothing about a completion of $F$ ($F\otimes\mathbb{Z}_p$ is one only for
  finitely generated $F$). Any other completed unstable item stays without a statement. The base
  $\mathbb{F}_q$ carries `ringChar k ≠ 2` ($q$ is odd), and a requirement of a base without a Lean rendering
  leaves the item without a statement (category `requirement`) instead of being dropped. Every requirement in use has one
  since 2026-12-18: `cd_le_2` is `IsLowDimensional k`, that is `TauCeti.cohomologicalDimension (Field.absoluteGaloisGroup k) ≤ 2`,
  the supremum over all primes (Ormsby–Østvær, Definition 1.1; `Interface/Motivic.lean`).
- **Bounds of open values** (§2.3.1). `contains A` is `∃ f : A →+ G, Function.Injective f`, `surjects_onto A` is
  `∃ f : G →+ A, Function.Surjective f`, joined by `∧`; the LaTeX of the bound is read as a term (`\mathbb{Z}/8\oplus
  (\mathbb{Z}/3)^{2}` as `Z/8 + (Z/3)^2`), a family's `@{p}` as its parameter; `nonzero` is `Nontrivial G`. A bound
  with `adams_m` or `two_part` reads it as `adamsM`, `twoPart` (natural numbers, no hypothesis); one with another function has no
  statement (category `expression`); an open value whose bounds are only a `note`
  has none (category `open`). Such a value is counted as open, not among the items whose statement is missing
  (Konrad, 2026-12-18): the report lists it under `open`, `/lean/` under "Open values", `STATUS.md` in a count of its own.
  A bound that is not a term leaves its item among the missing ones (category `bound`). Since 2026-12-17 the LaTeX of a bound is read with all symbols of the vocabulary
  (`\KM_{@{n+2}}/24`), a bound of a sheaf is `AbSheaf.Contains` or `AbSheaf.SurjectsOnto` (a mono, an epi of sheaves), and a
  value with one unknown end (`A . ?`, `? . B`) states the other end in the same way.
- **Very effective hermitian K-theory**: `pi_kq` is `PiKQ`, the very effective cover of `KQ` (`VeryEffectiveCover.lean`). Like `KQ` it
  is meant for $2$ invertible: over $\operatorname{Spec}\mathbb{Z}$ and in characteristic $2$ the symbol has no rendering. The two
  items there (Röndigs, arXiv 2610.03069v2) take $\mathbf{KQ}$ from Calmès–Harpaz–Nardin, built on homotopy symmetric forms
  (his §4, first sentence, and the proof of Proposition 4.6); our `KQ` has the symmetric forms of Schlichting's complexes, and that the
  two agree where $2$ is not invertible is a theorem we do not have. So the symbol stays without a rendering there (2026-12-18).
- **The free strongly $\mathbb{A}^1$-invariant sheaf of groups**: `FA1` with the index $1$ is `FA1Gm k` (`Interface/Motivic.lean`), a
  structure with Morel's universal property: a strongly $\mathbb{A}^1$-invariant sheaf of groups (bijections on the sections and on
  $H^1_{Nis}$ along $X\times\mathbb{A}^1\to X$, his Definition 7) with a pointed map from $\mathbb{G}_m$ through which every pointed
  map to such a sheaf of groups factors by exactly one homomorphism (`Theory/Motivic/StronglyA1Invariant.lean`). It is a property and not
  a sheaf with a name, so a cell of groups with this value states `∃ F : FA1Gm k, GrpSheaf.Iso (cell) F.obj`: that a free one exists is a
  part of the statement, not a hypothesis and not hidden in a definition (unlike the completed sphere, which a statement takes as given).
  Any two are isomorphic (proved). The statement is an abstract isomorphism of sheaves of groups: it does not name Morel's map
  $\theta\colon\mathbb{G}_m\to\pi_1^{\mathbb{A}^1}(\Sigma\mathbb{G}_m)$ or say that it is the universal one, and until
  `IsStronglyA1Invariant` is shown to pass to isomorphic sheaves of groups it does not give in Lean that the cell itself is strongly
  $\mathbb{A}^1$-invariant. Other indices would need the smash powers of $\mathbb{G}_m$ and have no rendering; the `extension`
  of a value (here the central extension by $\mathbf{K}^{MW}_2$) is for display and is in no statement.
- **Exponent and direct-sum rules**: §2.4.1, §2.4.2.

---

## 6. Static browser (`web/`) and site

### 6.1 Stack [Q3]

Recommended: **no framework**, like `assess`: a Node build script renders every page to
static HTML with **KaTeX at build time** (no KaTeX JavaScript shipped), plus one small
vanilla ES module (typed via JSDoc + `tsc --checkJs`) for filtering and highlighting.
Reasons: strict CSP (`script-src 'self'`), every page works without JavaScript, minimal
pinned dependency surface (playbook §3.2), and the sibling repo's build is the template.
Astro (as in v0.1) is the alternative; it adds a framework and a bigger supply chain for
little gain here.

### 6.2 Pages

The v0.2 table had `/` as the motivic explorer, `/s/<p>-<q>/`, `/e/<id>/`, `/f/<id>/` and
`/projection/`; replaced on 2026-12-04 by the per-atlas addresses of §13.5. Now:

| path | content |
|---|---|
| `/` | the classical unstable explorer, with the atlas cards below (§6.3) |
| `/<atlas-path>/` | explorer of one atlas; a paged atlas (one grid per sphere) opens on its default sphere ($S^{3,2}\simeq\mathbb{A}^2\smallsetminus0$ in the motivic unstable atlas), under the atlas's own heading and a sentence on what it holds, the sphere and its picker below them (2026-12-07) |
| `/<atlas-path>/s/<p>-<q>/` | grid page per target sphere of a paged atlas (no-JS fallback, linkable) |
| `/<atlas-path>/e/<id>/` | **canonical entry page**: statement, value, sketch, citations with locators, techniques, implications, verification, Lean box, "cite this" (BibTeX + stable URL), dataset version |
| `/<atlas-path>/f/<id>/`, `/t/<id>/`, `/r/<id>/` | family page with its parameter constraints and expanded cells; table page; rule page |
| `/<atlas-path>/t/<id>/lean/` | a table's Lean statements, one per value (2026-12-07; §5.5) |
| `/maps/`, `/maps/<id>/` | the maps between atlases (replaces `/projection/`), a line each, and the exact sequences; per map its example, map rules and sources (§13.50) |
| `/open/`, `/open/groups/`, `/open/solved/` | open problems (§13.4, §13.13, §13.22); what is known about the groups not determined (§13.50); the settled problems |
| `/tools/`, `/tools/speed/`, `/tools/others/` | the atlas's own programs (§13.38); what they cost and why `cmot` is fast (§13.50); computational tools of others (§13.17) |
| `/corrections/`, `/corrections/<id>/` | mistakes in the literature, a page per entry, and the atlas's own (§13.14); `/dissent/`, the name until 2026-12-23, forwards |
| `/techniques/`, `/techniques/<id>/` | technique index; per technique a brief summary and, where there is one, a worked example (`example`, at most 120 words, E046), both written from their sources (with locators and verification badge), and its coverage; "Highlight in the atlas" opens a view in which the technique highlights at least one cell; an open cell is never highlighted |
| `/notes/`, `/notes/<id>/`, `/notes/<slug>/`, `/notes/history/works/` | notes (§13.7): numerology, later interpretation, a line each and a page per note (§13.50); each also shown in the drawer of the cells it is about and on the page of its stem; the seven essays |
| `/refs/`, `/refs/<id>/` | bibliography, one line per work; a work: what it contains, what was read, what cites it (§13.50) |
| `/lean/` | what a proof covers, what is proved, targets (§5.5) |
| `/lean/statements/`, `/lean/statements/<atlas>/`, `/lean/statements/maps/` | every generated statement by atlas, the map rules' statements, skipped items with reasons (§13.50) |
| `/lean/definitions/`, `/lean/elsewhere/` | the notions defined by hand, companions, toolchain; formalizations in other projects and systems (§13.50) |
| `/conventions/` | §1, normative |
| `/about/`, `/impressum/`, `/privacy/` | as in the sibling sites [Q4]; text in `web/content/*.md` |
| `/contribute/`, `/submissions/` | the write path (§14.4); without it (`SPHERES_WRITE=0`) a line that it opens soon |
| `/atlas.json`, `/atlas.schema.json` | the data with its release, commit and build date (§13.25), and the schema, for reuse |
| `/data/`, `/data/cells.json`, `/data/<atlas-path>-cells.json`, `/data/<page path>.json`, `/data/{cells,page}.schema.json` | the cells with their values as data, and each page's raw data (§13.26), and a page that explains the files |

### 6.3 Grid explorer

- Filters: target sphere, base, level, status ("proved" in two parts since 2026-12-16: `lean`, proved in Lean here, and
  `literature`, without a Lean proof here; `?status=proved` is both), verification level, regime, techniques
  (grouped by category: realization, comparison, spectral_sequence, operations, obstruction,
  localization, geometric).
- Highlight modes: *primary only*, *primary + contributory*, *dim non-matching*.
- Live counters: "14 of 42 cells involve `hopf_fiber_sequences` or `motivic_ehp`".
- Cells: short value, typeset at build time (plain HTML in KaTeX's fonts where simple, §13.23); status by **colour and glyph** (✓ proved, ◐ conditional,
  ◇ conjecture, ? open); derived cells (family/rule/specialization) visibly lighter with
  their origin in the tooltip; the `morel_vanishing` region hatched, labelled once.
- Clicking a cell opens the entry drawer (same content as `/e/<id>/`, which it links to).
- The whole state lives in the URL query (shareable views); the explorer stores nothing in the
  browser (§11a). v0.2 allowed `localStorage` for UI conveniences; none is used. The only thing the site
  keeps there is the choice of light or dark, while it differs from the system's (the privacy page).
- Accessibility: a real `<table>` with row/column headers, roving-tabindex keyboard
  navigation, focus-visible styles, `prefers-color-scheme` and `prefers-reduced-motion`.
- **The console** (Konrad, 2026-12-04; a quiet nod to LCARS, toned down the same day): above every
  explorer, in place of the breadcrumb, rows of rounded buttons (a fourth, *Coeff.*, since §13.15). *Atlas*: one per atlas,
  since 2026-12-16 on a board with their signs (§13.30), the current one inverted; they are links. *Base* and *Show*
  (sections or sheaves): the current choice filled. Hovering or focusing a button shows its
  view at once in the grid (another atlas: its default view, values typeset at build time, in one
  data module shared by every explorer page, §13.23); clicking keeps it. Rows with one choice show it
  disabled. The default level is **sections** wherever an atlas has both; the home page opens on
  the classical unstable explorer, with the atlas cards below.
- **Coefficients** (Konrad, 2026-12-04): a fourth console row, *Coeff.*, between *Base* and *Show*: ℤ · ℚ · ℤ₍ₚ₎ · ∧ₚ ·
  [1/char] and the prime $p$; proved, computed and integral values as in §13.15.
- **Wild guesses** (for fun): the drawer of a cell without a known value (empty, or `open_unknown`)
  on the base and level shown ends, after "All values here", "Known" and any exponent, with a row
  *Wild guess*: the guess and its reason. The guess for a cell is a value another atlas
  has there, as if the map in between were an isomorphism: a conjecture from the literature first,
  then a link at the same base, stabilization before realization and underlying, completion and
  $C_2$ maps, real realization and fixed points last; with no link, $\mathbb{Z}/2$. A guess never contradicts
  what the atlas knows of the same group (Konrad, 2026-12-16; `web/lib/guess.mjs`): proved values at a prime, also
  those of the 2-primary base, the rank, the bounds (*contains*, *surjects onto*, *nonzero*), exponent rules and
  proved suspensions. The first link that fits is the guess; if none does, the best one is corrected prime by prime, and the
  reason says so. Where a known fact cannot be compared (a sheaf, a K-group), the guess is the one known bound or there is
  none. The build stops on a guess that contradicts a fact. Guesses are
  computed at build time (`g` per cell and state, reasons in `why`), drawn muted and italic in a
  dashed outline with ⚂ (a die; not "?", which means open) and the words "not mathematics", as on
  `/open/` (§13.22). A cell listed on `/open/` then links to its own row there (*Open problems*,
  anchor `#cell-<atlas>-<cell id>` on the cell's first row). Until 2026-12-07 a hover-only button in the *Show* row filled the grid with
  them; Konrad dropped it: the drawer is enough.

### 6.4 Implications and projection view

Replaced on 2026-12-04 by §13: the drawer's "In other atlases" (§13.9) and `/maps/` show the links
between cells; `external_targets` and `/projection/` are gone. The v0.2 text:

Entry pages show the implication strip (complex, real, $C_2$, étale, stable) with the
computed target, the known map property and the target's own value from
`external_targets`. `/projection/` lists every external target that has at least one
incoming edge, grouped by kind, each with the motivic entries that map to it.

### 6.5 Site build and deploy (playbook §3.10, §5)

- `site/site.env`: `SITE_ORIGIN=https://spheres.konradvoelkel.com`, `STAGING` (1: noindex meta, `robots.txt`
  disallow all, banner on every page; 0 since 2026-12-07: `robots.txt` allows every robot except on `/api/` and
  `/mod/`, names the sitemap; `/llms.txt` points programs and agents at `/data/` and `atlas.json`), `PUBLIC_REPO`.
  The imprint data (author, contact, address) is in the gitignored `site/site.local.env` (start from
  `site/site.local.env.example`; the server's publisher reads `/etc/spheres/site.local.env`, written by the role);
  the build stops without it.
- `site/build.sh` (runs `web/build.mjs`): assemble into `dist/`, stamp version and date from
  git, fail on unfilled placeholders, precompress `.br`/`.zst`/`.gz`.
- `site/deploy.sh`, two modes: `rebuild` (since 2026-12-06) asks the publisher on the server to build `origin/main` (§14.5); `files`, before
  the write path: completeness check of `dist/`, then the canonical
  `rsync -a --chmod=D755,F644 --delete --itemize-changes ${DRY_RUN:+--dry-run} …`;
  accepts only `DRY_RUN=1` or unset; first output line says which.
- **Server repo**: DNS `A`/`AAAA` for `spheres` (and `MX` if the
  impressum address lives there) in `dns/zones/konradvoelkel.com.yml`; role `spheres`
  (Caddy block, docroot `/srv/spheres/www`, strict CSP compatible with build-time KaTeX,
  `X-Robots-Tag: noindex` while staging). Prepared as a diff; **DNS first, then Caddy,
  each applied only on Konrad's go-ahead**, as is every deploy.
- No third-party requests, no analytics, self-hosted fonts (KaTeX fonts included).

---

## 7. Repository layout (revised 2026-12-06)

```text
spheres/                           # repository `spheres` [Q4]
├── README.md  CLAUDE.md  SPEC.md  DEVELOPMENT_PLAN.md  STATUS.md  CHANGELOG.md  TODO.md
├── SECURITY.md  LICENSE  LICENSE-DATA.md  check.sh
├── data/atlas.yaml
├── schema/atlas.schema.json
├── scripts/                       # Python 3.14, uv, pinned (pyproject.toml + uv.lock)
│   ├── atlas/                     # package: loader, model, terms, domain, checks, kinds, coefficients, lean, contrib, …
│   ├── literature/  leads/        # packages: the literature campaign (lit.py), the leads pipeline
│   ├── validate_atlas.py  fmt_atlas.py  build_browser_data.py  sync_lean_stubs.py
│   └── apply_contribution.py  frontier.py  lit.py  status_numbers.py
├── tests/                         # pytest; fixtures/
├── service/                       # the write path (§14): web, mod, publish, dev, store, drafting, fake_claude
├── lean/
│   ├── README.md  lean-toolchain  lakefile.toml  lake-manifest.json  AxiomAudit.lean
│   └── AtlasOfSpheres/              # generated: Maps.lean and one folder per atlas:
│                                  # Unstable/S_<p>_<q>.lean, ClassicalUnstable/, ClassicalStable/, MotivicStable/,
│                                  # EtaPeriodic/, C2Unstable/, C2Stable/, Etale/, ClassicalSO/, ClassicalSU/, ClassicalSp/,
│                                  # Exceptional/ (Entries, Tables, Families, Rules).
│                                  # By hand: Core.lean and Interface/ (the notions, one file per atlas; a generated
│                                  # file imports only its own), TauCeti.lean, Theory/<Area>/ (the proofs, one folder
│                                  # per area), ForMathlib/, ForTauCeti/ (lean/README.md)
├── web/                           # Node, pinned (package-lock), build-time KaTeX
│   ├── build.mjs  katex-macros.json  lib/                     # the entry; lib/: pure helpers with unit tests
│   ├── site/                      # the generator: config, bundle, parts of a page, pages/ (one module per kind), write, check
│   ├── assets/                    # what the browser gets: app.js, explorer.js, drawer.js, grid-core.js, style/ (one style.css in the end), …
│   ├── content/                   # about, conventions, impressum, privacy (Markdown with {{placeholders}})
│   ├── test/                      # node:test
│   └── e2e/                       # the Playwright smoke
├── site/{site.env, build.sh, build-server.sh, quick-check.sh, deploy.sh, deploy-app.sh}   # deploy.local.env gitignored
├── docs/                          # VERIFICATION.md: what was read, per item (§12 [Q2]); the changelog before v0.4.0
├── research/                      # open notes; archive/ (decided); literature/ (README.md tracked, the campaign data local)
├── .claude/{agents, skills}/      # the literature reader and the /literature skill
└── .github/workflows/ci.yml
```

---

## 8. CI (`.github/workflows/ci.yml`)

Actions pinned by SHA; same steps runnable locally via a pre-push hook. The plan of v0.3:

1. `data`: `uv sync --frozen`, formatter check, validator (`--format github`), pytest.
2. `lean-sync`: `sync_lean_stubs.py --check` (pure Python, fast, blocking).
3. `lean-build`: `lake exe cache get && lake build` (blocking; `sorry` is a warning, errors fail).
4. `web`: `npm ci`, build (KaTeX strict), node tests, Playwright smoke on the built `dist/`
   (grid renders, filter changes the URL, entry page works with JS disabled, no
   third-party requests).

As built since 2026-12-23 (`research/fast-ci.md`): `checks` (ruff, mypy, Lean sync, Node tests), `tests` (pytest in two
parts; it also validates the data and their format), `site` (the build, handed on as an artifact), `browser` (Playwright in
three parts on that site), `data-and-site` (passes if those four do), and `lean` (`lake build`, axiom audit, debt report). The Lean job
does not build when `main` has a green run with the same key: a hash of everything the job reads (`scripts/lean_key.py`). When it builds, it starts from
the last build of `main`, and Lake rebuilds what changed. A nightly run builds without either. `./check.sh` runs
the same locally and from the pre-push hook, side by side.

---

## 9. Seed content (Milestone 1) — candidates, all ⚠ verify

Proposed seed: 3 families/rules plus ~12–20 explicit entries, deliberately spread over
statuses, bases and techniques so every UI path has real data. **None of these is asserted
here; each becomes an entry only after its source has been read at a locator.** [Q1] [Q2]

| id (draft) | cell / content | source to check |
|---|---|---|
| `morel_vanishing` (rule) | $\pi_{a,b}(S^{p,q})=0$ for $m<0$ | Morel 2012 (unstable connectivity) |
| `morel_line` (family) | $\pi_{s+b,b}(S^{s+q,q})\cong\mathbf{K}^{MW}_{q-b}$, $s\ge2$ or $s=1,q\ge2$ ($s=p-q$ here, as in v0.2) | Morel 2012 |
| `hopf_iso` (rule) | $\pi_{a,b}(S^{2,1})\cong\pi_{a,b}(S^{3,2})$, $a-b\ge2$ | Morel 2012 / Asok–Fasel |
| `pi1_p1_extension` | $1\to\mathbf{K}^{MW}_2\to\pi_1^{\mathbb{A}^1}(\mathbb{P}^1)\to\mathbb{G}_m\to1$, non-abelian | Morel 2012 |
| `pi_2_1_of_s_2_1` | $[\mathbb{P}^1,\mathbb{P}^1]_* \cong \mathrm{GW}(k)\times_{k^\times/k^{\times2}}k^\times$ | Morel 2012; Cazanave 2012 (naive) |
| `pi_3_2_of_s_2_1` | $\pi_{3,2}(\mathbb{P}^1)\cong\mathbf{GW}$, generated by $\eta$ | derived from the above |
| `pi_3_2_of_s_3_2` | $\mathbb{A}^1$-Brouwer degree, $\mathrm{GW}(k)$ | Morel 2012; Kass–Wickelgren (local degree) |
| `pi_n_of_a_n_minus_0` | first stem past Morel: extension involving $\mathbf{GW}^n_{n+1}$ | Asok–Fasel (JAMS 2014) |
| `pi_3_of_a_3_minus_0` | $0\to\mathbf{F}_5\to\pi_3^{\mathbb{A}^1}(\mathbb{A}^3\smallsetminus0)\to\mathbf{GW}^3_4\to0$ | Asok–Fasel (Duke 2014) |
| `pi_2_of_a_2_minus_0` | via $\mathrm{SL}_2\simeq\mathbb{A}^2\smallsetminus0$ | Asok–Fasel / Morel |
| `simplicial_suspension` | EHP-type sequence results | Asok–Wickelgren–Williams 2017 |
| `stable_pi0` (stable) | $\pi_{-n,-n}(\mathbb{1})=\mathbf{K}^{MW}_n$ | Morel |
| `stable_pi1` (stable) | $0\to\mathbf{K}^M_{2-n}/24\to\pi_{n+1,n}\mathbb{1}\to\pi_{n+1,n}f_0\mathrm{KQ}$ | Röndigs–Spitzweck–Østvær (Annals 2019) |
| `freudenthal_range` (rule) | $\mathbb{P}^1$-Freudenthal range | Asok–Bachmann–Hopkins |
| specializations | `C`, `R`, `F_q` values of the above via `sheaves.evaluations` ($\mathrm{GW}(\mathbb{C})=\mathbb{Z}$, $\mathrm{W}(\mathbb{R})=\mathbb{Z}$, $\mathrm{W}(\mathbb{F}_q)$ by $q \bmod 4$, …) | standard; cite Lam / Milnor–Husemoller |
| conditional / conjecture | 1–2 entries chosen with Konrad (e.g. a Suslin-conjecture-type consequence via Asok–Fasel–Williams) | Asok–Fasel–Williams (Invent. 2020) |
| `Spec_Z` | 2–3 explicit `open_unknown` cells with bounds, to exercise that path | — |

---

## 10. Milestones with acceptance criteria

**M0 — Scaffolding.** git on `main`, `CLAUDE.md` (with the playbook pointer), `STATUS.md`,
`DEVELOPMENT_PLAN.md` §1 (decisions from §12), `CHANGELOG.md`, `TODO.md`, licences, pinned
toolchains (uv, Node, Lean), pre-push hook. *Done when* an empty pipeline runs green
locally and in CI.

**M1 — Conventions, schema, validator, seed.** §1–§3 implemented; every error code has a
failing fixture; seed from §9 entered, each at least `citation_checked` or explicitly left
`unverified` with a reason. *Done when* validator + pytest are green and `/conventions/`
text is final.

**M2 — Browser MVP on staging.** Bundle, grid, entry pages, technique highlighting,
implication strip, refs, KaTeX strict, Playwright smoke; server role and DNS applied with
go-ahead; first deploy to spheres.konradvoelkel.com (staging). *Done when* the live site
passes the smoke run against its own origin (content-type and length checked, not only
status codes — playbook §4/§6).

**M3 — Lean registry.** `Core.lean`, generated stubs, `--check` / `--generate`, axiom
audit, `/lean/` roadmap page, Lean CI job. *Done when* `lake build` is green and the audit
matches YAML.

**M4 — Comparison and expansion.** Redefined on 2026-12-04 by §13 (v0.2: `external_targets`
with sourced classical / stable values and `/projection/`). Sourced classical and stable values
in atlases of their own, the maps between atlases with transport and cross-atlas checks (§13.5),
`/maps/`; done. The `freudenthal_range` rule is done (map rules `abh_p1_freudenthal_iso`, `abh_p1_freudenthal_edge`,
2026-12-04). Open: the imports from stable computations it
allows (over $\mathbb{C}$: Isaksen–Wang–Xu; over $\mathbb{R}$: Belmont–Isaksen; over
$\mathbb{F}_q$: Wilson–Østvær), more bases and stems (`TODO.md`).

The milestones after M9 (the site M10, the repository M11, submissions M12, data M13, public M14) are in
`DEVELOPMENT_PLAN.md` §2.

---

## 11. Assumptions taken unless you say otherwise

1. English-only site and data.
2. Python 3.14 + uv for data/Lean tooling (3.13, the server's, stays supported), Node (version as in `assess`) for the site; all
   dependencies pinned with lockfiles; Lean pinned to a mathlib release tag.
3. Staging (`STAGING=1`) until you decide to publish; no analytics; no third-party requests.
4. Impressum/privacy built from `site.env` the way `assess` does it, contact
   `mail [at] spheres …` via a Fastmail plus-address (needs `MX` records — part of the
   server-repo diff).
5. Server-repo changes are prepared as a diff and applied only on your go-ahead (DNS first,
   then the role); every deploy runs `DRY_RUN=1` first and needs your word.
6. The working directory stays where it is.

## 11a. As implemented (2026-12-04)

- Display windows (`atlases[].display` in the YAML; as of 2026-12-16): motivic unstable $p\le14$, $q\le7$,
  $m\in[-1,4]$, $t\in[-q,4]$; $C_2$ unstable $p\le8$, $q\le4$, $m\in[-1,4]$, $t\in[-q,4]$; motivic stable
  $m\in[-1,64]$, $w\in[-5,6]$; $\eta$-periodic $m\in[-1,24]$; $C_2$ stable $m\in[-3,12]$, $w\in[-9,16]$; classical
  unstable $n\le90$, $k\in[-1,89]$ (since 2026-12-25); étale $n\le10$, $k\in[-1,13]$; classical stable $k\in[-1,126]$. The YAML is
  authoritative. Cells beyond the sourced data stay empty ("nothing catalogued"), never open.
- The boundary of the known stays visible (Konrad, 2026-12-04): `display` is the minimum window. If the last
  column (stem $k$ of the classical and étale atlases, Milnor–Witt stem $m$ of the stable motivic and $C_2$ atlases) has no
  cell without a value, `build_browser_data` widens the window to the first column that has one (looking at most 120
  columns further). The validator's E032 still uses `display`.
- Titles may contain `$math$`; HTML renders it, `<title>` and the drawer get a Unicode rendering.
- Rule pages live at `/r/<id>/`; families at `/f/<id>/`; entries at `/e/<id>/`.
- The explorer embeds its data per sphere page (no fetch at runtime, `connect-src` can stay narrow)
  and keeps its whole state in the URL; nothing is stored in the browser (§6.3).
- Lean: the toolchain is §5.4; the audit runs `#print axioms` and classifies `sorry` / `proved modulo placeholders` (no longer occurs) /
  `proved` / `foreign axioms`.
- CI runs on GitHub's `ubuntu-24.04` runner, and stays there: a public repository must not use the owner's own runner, where a fork's pull request
  would run.

## 12. Decisions (Konrad, 2026-12-04)

- **[Q1] Seeds:** the v0.1 cells on $S^{2,2}=\mathbb{G}_m^{\wedge2}$ are dropped; the core seeds are
  $\pi_{3,2}(S^{3,2})$ (degree, $\mathrm{GW}$), $\pi_{3,2}(S^{2,1})$ (Hopf map $\eta$),
  $\pi_1^{\mathbb{A}^1}(\mathbb{P}^1)$, $[\mathbb{P}^1,\mathbb{P}^1]$ and Morel's line as a family.
- **[Q2] Verification:** Claude drafts entries and reads each cited source at the stated locator
  before marking `citation_checked`; what cannot be confirmed stays `unverified` with a reason.
  `expert_reviewed` was Konrad's until 2026-12-07, when he retired it: no expert review, the last step is Lean.
- **[Q3] Web stack:** static, no framework, KaTeX at build time, one vanilla ES module.
- **[Q4] Repository:** private GitHub repo `konradvoelkel/spheres` (named `motivic-sphere-atlas` until 2026-12-05); code MIT
  (Apache 2.0 since 2026-12-16), data CC BY 4.0 (since 2026-12-23 the texts and pictures too, `LICENSE-DATA.md`); staging with `noindex` until a pre-publication audit.

Still open, with defaults in force: which 1–2 conjecture/conditional entries Konrad wants
(default: chosen from what the sources support, flagged for review); display windows (§11a).
The default sphere on `/` ($S^{3,2}$) was replaced on 2026-12-04: `/` opens on the classical
unstable explorer; the motivic unstable explorer opens on $S^{3,2}$ (§6.2).

---

## 13. v0.3: a family of atlases (Konrad, 2026-12-04; implemented the same day)

**Change of scope.** The atlas is not one motivic table with "projections" to other worlds. It is a
family of atlases of homotopy groups of spheres, one per homotopy theory, each first-class (own
entries, own grid, own sources, own conjectures), joined by the comparison functors between them.
Seeing all of them side by side shows which values are forced, which are only constrained, and
which conjectures are consistent with what the other theories know. Two roadmaps come out of it:
known statements to formalize in Lean, and open conjectures to prove.

### 13.1 Atlases

| id | groups | indices | base / context | first natural sources |
|---|---|---|---|---|
| `classical_unstable` | $\pi_{n+k}(S^n)$ | $n\ge1$, stem $k$ | integral, $p$-local, rational | Toda; Hatcher for low degrees |
| `classical_stable` | $\pi_k^s$ | stem $k$ | integral, $p$-complete | Toda; Isaksen–Wang–Xu |
| `motivic_unstable` | $\pi_{a,b}(S^{p,q})$ | as §1 | field / scheme, as §1.5 | Morel; Asok–Fasel; ABH (the current seed) |
| `motivic_stable` | $\pi_{s,w}(\mathbb{1}_k)$ | stem $s$, weight $w$ | field / scheme | Morel; Röndigs–Spitzweck–Østvær; Dugger–Isaksen; Isaksen–Wang–Xu; Belmont–Isaksen; Wilson–Østvær |
| `equivariant_unstable` (as built: `c2_unstable`) | $\pi^G_V(S^W)$ | $V, W \in RO(G)$ | the group $G$ ($C_2$ first, then $C_p$, …) | Araki–Iriye (C₂); later literature |
| `equivariant_stable` (as built: `c2_stable`) | $\pi^G_V(\mathbb{S})$ | $V\in RO(G)$ | $G$ | Araki–Iriye; Bredon; Landweber |
| `etale` | $\pi_a(S^p)^\wedge_\ell$ with Galois action | as classical, plus weight | finite field / $\ell$ | from comparison theorems |
| `eta_periodic` (2026-12-05, §13.16) | $\pi_m(\mathbb{1}_k[\eta^{-1}])$ | Milnor–Witt stem $m$ | field, char $\neq2$ | Bachmann–Hopkins; Ormsby–Röndigs; Guillou–Isaksen; Andrews–Miller; Wilson |
| `classical_su`, `classical_so`, `classical_sp` (2026-12-17, §13.34) | $\pi_i(\operatorname{SU}(n))$, $\pi_i(\operatorname{SO}(n))$, $\pi_i(\operatorname{Sp}(n))$ | size $n$ of the matrices, degree $i$ | integral | Bott; Mimura–Toda; Kervaire; Mimura |
| `exceptional` (2026-12-17, §13.37) | $\pi_i(G_2)$, $\pi_i(F_4)$ | rank $n$ of the group, degree $i$ | integral | Mimura; Miyauchi–Mukai–Ohara; Yang et al. |
| `motivic_sl`, `motivic_sp`, `motivic_spin`, `motivic_exceptional` (2026-12-24, §13.54, §13.56) | $\pi_{a,b}(\operatorname{SL}_n)$, $\pi_{a,b}(\operatorname{Sp}_n)$, $\pi_{a,b}(\operatorname{Spin}_n)$, $\pi_{a,b}(G)$ for the split groups | size $n$ of the matrices or rank, $(a,b)$ as for spheres | field / scheme, as `motivic_unstable` | Asok–Fasel; Morel–Sawant; Asok–Hoyois–Wendt |
| `c2_su`, `c2_spin`, `c2_sp`, `c2_exceptional` (2026-12-24, §13.57) | $\pi^{C_2}_{i+b\sigma}(G)$ for the compact groups with the involution of the split form | size or rank $n$ of the compact group, $(a,b)$ as for spheres | $C_2$ | Atiyah; Greenlees; Gritschacher–Hausmann; Morel–Sawant |

Each atlas declares its own index names, coordinates for its grid, validity condition (what an
"unstable sphere" is there), and default view. The YAML grows one level: `atlases:` with the
vocabulary per atlas; entries, families and rules carry `atlas: <id>`.

### 13.2 Comparison functors as first-class maps

Today's realizations become `maps` between atlases, each with an index transformation and the
bases on which it exists: complex realization (motivic/ℂ → classical), real realization (motivic/ℝ
→ classical, via real points), $C_2$-realization (motivic/ℝ → $C_2$-equivariant), underlying and
geometric fixed points ($C_2$ → classical), stabilization in every theory (Freudenthal ranges as
rules), étale realization (motivic/$\mathbb{F}_q$ → étale). An implication then links two **cells**
of two atlases, not a cell and a free-standing "external target"; `external_targets` dissolve into
entries of the target atlas.

### 13.3 Constraints and possible values

For every cell the build collects what the maps say about it: a value transported along a proved
isomorphism, a quotient or subgroup forced by a surjection or injection, a vanishing forced from
either side. These are shown as **derived constraints** with the chain of reasoning and the weakest
status and verification along it, never silently as values. A conjecture is checked against them
(consistent / in tension), and a cell that the constraints pin down completely is reported as
"determined by comparison", with the chain as its proof sketch.

### 13.4 Two roadmaps

- **Formalization roadmap** (`/lean/`): proved, checked statements across all atlases, grouped by
  the mathlib notions they need; classical stems give the first statements whose placeholders mathlib
  could actually replace.
- **Open-problems roadmap** (`/open/`): conjectures and open cells across all atlases, each with its
  constraints from the other atlases, the conjectures it depends on or implies, and the sources.

### 13.5 As implemented (schema 2, 2026-12-04)

- Name **Atlas of Spheres** (Konrad). Atlases: `motivic_unstable`, `motivic_stable`,
  `classical_unstable`, `classical_stable`, `c2_unstable`, `c2_stable`, `etale`, and since 2026-12-05
  `eta_periodic` (§13.16): eight; kinds, indices, grids and the index transforms of every map are in
  `scripts/atlas/kinds.py`.
- $C_2$ atlases use Dugger–Isaksen's indexing ($S^{p,q}$ with $p-q$ trivial and $q$ sign
  representations; stems $\pi^{C_2}_{s,w}$), which makes $C_2$-realization the identity on indices.
- The étale atlas is indexed like the classical one ($\ell$-completed $S^n$); Galois weights over
  finite fields are not modelled yet.
- New item kinds: **tables** (values taken over from a published table: one source, one
  verification, many cells) and **map rules** (what a map does on a region, e.g. Freudenthal,
  Dugger–Isaksen). Entry implications are `{via: <map>, property, qualifier}`.
- **Transport**: along proved, unqualified isomorphisms (map rules or entry implications),
  in both directions, marked "↔" with the weaker status and verification; and along proved
  map rules with property `completion` (classical → étale, `bousfield_kan_completion`), forward only. Since
  2026-12-06 these passes repeat until nothing new comes (at most 16 maps far), so a value goes along a chain
  (motivic → classical → stable) with the weakest status and verification of the chain and `via` naming the
  maps; it never returns to a slot it passed through, and a value that names its own target cell (`pi^s_k` at
  stem $k$) is not carried. A map rule with `level: sheaf` between motivic atlases carries sheaf values too, at
  sheaf level. Completion: a value
  $A$ becomes `T.complete(A)` ($\mathbb{Z}\mapsto\mathbb{Z}_\ell$, $\mathbb{Z}/n\mapsto(\mathbb{Z}/n)^\wedge_\ell$, summand
  by summand). **W065** reports two cells joined by such an isomorphism that hold different values, or an
  étale cell that is not the completion of its classical cell; symbolic `\pi^s_k` in a value is
  resolved against the classical stable atlas before comparing.
- `default_base` (2026-12-07): the base an atlas opens on, one of its `bases`; without it the first. The motivic
  stable atlas opens over ℂ (SEO audit 2026-12-07: over a perfect field $k$ its default view showed 24 of its 792
  cells with an integral value; over ℂ, 101 have one and 690 more a 2-complete or other localized one). The base buttons keep the order of
  `bases`; `?base=` names any base but the default.
- URLs `/<atlas-path>/`, `/<atlas-path>/s/<p>-<q>/` for paged atlases, `/<atlas-path>/{e,f,t,r}/<id>/`;
  `/maps/`, `/open/`, `/lean/`. No redirects from the schema-1 addresses (Konrad: staging only).
- `external_targets` are gone; their values now come from the tables of the classical atlases (transcribed
  from Hatcher's tables; since 2026-12-06 with Toda 1962 cited as their original source).

### 13.6 Migration (done)

Done by a one-off script on 2026-12-04. The schema-1 seed became `atlas: motivic_unstable`. The classical and stable values now stored as
`external_targets` move into `classical_unstable` and `motivic_stable` entries with the same
citations. URLs gain the atlas: `/motivic-unstable/s/3-2/`, `/motivic-unstable/e/<id>/`, without
redirects (staging only, so nothing external depends on them yet).

---

### 13.7 Notes: why the numbers are what they are (Konrad, 2026-12-04)

Konrad: entries like $\mathbb{Z}/264\oplus\mathbb{Z}/2$ should say how 264 arises, and the atlas could
keep a list of such numerological facts; interpretation (framed cobordism, the sphere spectrum as a
basis below the integers) is a further kind of the same. Implemented as top-level `notes`:
`{id, kind: numerology | interpretation | beyond, title, text, about, citations, verification}`, where
`about` lists cells as `{atlas, source, target?}` (a cell without `target` in a paged atlas means
every target). Written by Claude from the cited passages, under E046 (≤160 words, short quotations,
a locator on every citation), with the same verification levels as results. Shown under "Why this
number?" (numerology) or "What it means" (interpretation) in the drawer of each cell named in
`about`, and all together on `/notes/`.

2026-12-05 (Konrad): a third kind `beyond` holds what the literature knows that the atlases do not
show as cells (other completions, localizations, bases); the drawer heads it "Beyond the atlas".
`/notes/` has three sections (Numerology, Interpretation, Beyond the atlas), each ordered like a
textbook from the oldest discovery to the newest: by the year of the oldest `original` (or role-less)
source cited, else of the oldest source, shown next to the title. The line about quotations is not
repeated under each note; the page says once that the notes are written by Claude from the cited
passages.

2026-12-23 (Konrad): the page of a stable stem lists the notes about it under "Why this group", each with its title and first
sentence, the essays about them first. Five **essays** of 550 to 700 words have a page each, `/notes/<slug>/`: why 24, the image of J,
exotic spheres, Hopf fibrations, exponents (texts in `web/content/essays/`, their notes in `web/site/essays.mjs`). They draw on
29 notes, which stay as captions to the cells and link to their essay. E046 does not apply to an essay; every statement in it
comes from its notes or names its source with a locator.

2026-12-25 (Konrad asked for a draft): a seventh essay, `/notes/history/`, is a history told through the works the atlas uses, about 5,700 words and
without short notes of its own (reworked the same day to about 9,000 words: explicit citations, chapters on chromatic theory and on foundations, "By Claude" under the title). An essay
cites with `[@Id]` or `[@Id, p. 3]`: a number in brackets that links to a list of references at its end, in alphabetical order (`web/lib/essay-cite.mjs`). An `Id` is a reference of
the atlas or an entry of `web/content/essays/<slug>.refs.json`, the works an essay cites that support nothing in the atlas; these are marked ∘ in the list and say what was read. Its table `/notes/history/works/` lists every work that something in the atlas cites, by decade, from the citations
(`web/lib/works.mjs`; personal letters are left out). What the text is meant to show, and its rules: `research/history-lens.md`.

2026-12-25 (Konrad chose 18 of 24 proposed subjects and asked for drafts): eighteen more essays of at most 1,150 words (the motivic sign: 500), with the
same citations and lists of references: weights, Ext charts, the maps, the base field, homotopy sheaves, the motivic sign, η, τ, $C_2$ and ℝ, slices, from unstable to stable, Toda
brackets, odd primes, the chromatic picture, Bott periodicity, exceptional groups, vector bundles, the Kervaire invariant. Each was read against its sources by a second reader; steps of
our own are marked in the text and listed in `docs/VERIFICATION.md`. `/notes/` lists the essays in groups (`ESSAY_GROUPS` in `web/site/essays.mjs`; the build fails if an essay is in none or in two).

2026-12-25 (Konrad: groups plus paths, and the history linked to the essays): `/notes/` has the history first, as the overview, then three suggested orders (`ESSAY_PATHS`), then the
groups. Each chapter of the history ends with a line of the essays on the same matter, and each essay names its chapter; both come from `HISTORY_CHAPTERS`, and the build fails if an
essay is in no chapter or in two. "Next" at the end of an essay is the next one of its group.

### 13.8 The selected cell, carried across atlases (Konrad, 2026-12-04)

Konrad: a selected cell should stay highlighted, and switching atlas should select the
corresponding cell there, so that the same place can be compared across atlases. Implemented:

- Clicking a cell selects it: a frame in `--sel` (orange, the complement of the petrol brand colour,
  light and dark), its row and column numbers in the same colour. The selection lives in the URL:
  `#cell=<id>` with the drawer open, `#sel=<id>` without. Escape closes the drawer and keeps the
  selection; Escape again clears it.
- The atlas buttons of the console then lead to the corresponding cell, with the drawer open if it is
  open here. No recorded link into that atlas: the button leads to the atlas as before. No guessing.
- The corresponding cell is one of the cell's recorded links (`grid-core.js` `correspond`), ranked:
  the cell this one was reached from (a round trip returns); a map starting from the base shown
  (real realization over ℝ); stabilization, then complex realization or underlying, then the others
  (`MAP_RANK`, shared with the wild guesses); the same value; the smallest indices. Over a stable
  stem this gives the first unstable cell of the stable range ($\pi^s_3\to\pi_8(S^5)$). A map into
  the target atlas that is evaluated over a base of it opens the target over that base
  (`?base=C` for complex realization).
- The reached-from cell travels in the URL as well (`&from=<atlas>:<id>`): the explorer still stores
  nothing in the browser (§11a, privacy page).
- Every link to another atlas (console and drawer) opens it over a base: the base the link is
  evaluated at (`at_base`; a map into this atlas names a base of the other one, stabilization keeps
  the base), else the only base the map is defined over (real realization: ℝ); a map out of this atlas
  defined over the base shown here, into an atlas that has it, uses that base. Clicking a cell writes
  its address (`?base=…#cell=…`); "Copy link" in the drawer copies it without `&from=`.
- The console had previews from 2026-12-04 to 2026-12-17: another atlas, base or view in the place of the grid while the pointer rested
  on its button. Removed (Konrad): more distracting than useful, and no viewpoint is the same on every atlas.

### 13.9 Reading the explorer: UX review of staging (2026-12-04)

A review of the live staging site at 1024 px, 375 px and in dark mode found the drawer long and the
sphere picker hidden. Implemented:

- **Drawer order.** Value, base, status, verification and source first; then "In other atlases";
  then the statement and citations of the source; then the notes. The title and the Close and Copy
  link buttons stay at the top while the drawer scrolls (sticky head).
- **In other atlases** is grouped by atlas and, within an atlas, by map ("← Geometric fixed points
  (over C₂)"), one short line per cell. At most three links per atlas show at once, isomorphisms
  first; the rest, and every link about whose map nothing is recorded, sit behind "+N more".
  Items are named by their titles (link to their page, internal id in the tooltip), here and on
  entry pages, `/open/`, `/refs/` ("Cited by"), `/lean/` and technique pages ("Used by").
- **Notes** in the drawer show their title, badge and first sentence; the rest opens on demand
  (`<details>`). The same notes sit on several cells (stems 3, 7, 11, 15, 19). `/notes/` shows them
  in full.
- **Coordinates** read the same in every atlas: the indices of the group, then those of the sphere,
  in the atlas's order (`i = 6, n = 3`; `a = 6, b = 4, p = 3, q = 2`; `k = 3`), then in parentheses
  the derived ones the axes use. The layout-only `row` of the stable atlases is not shown.
- **Sphere selector** (paged atlases): next to the $S^{p,q}$ heading, a popover labelled
  $S^{p,q}$ with the spheres in a grid (rows $q$, columns $p$), each link named as its page names the
  sphere ($S^{3,2}$; $S^{1+\sigma}$ in the $C_2$ atlas) with the number of cells with a value as
  secondary text. It keeps the view (base, filters) like the old picker; Escape or a click elsewhere
  closes it.
- **Empty atlases** say so above the grid ("Nothing is catalogued in this atlas yet"), and their home
  cards say "nothing catalogued yet; maps from other atlases only". Home cards count cells *with a
  value* at some level and base (classical unstable: 97, as the grid shows), and say "1 result".
- **Coverage.** What each source table on the page covers ("… ($1\le n\le8$, $1\le i\le12$); outside these
  ranges an empty cell means not entered yet, not unknown") stands in the Source line of the box under the grid
  (§13.25); the grid caption links to it and to the conventions.
- **Phone width.** The console folds to one line ("Atlas: Classical unstable · spaces · groups ▾")
  below 40rem; legend items wrap. (The grid's scroll box with sticky row and column numbers was replaced by the map
  of §13.28 on 2026-12-07.)
- **Technique pages** link to each atlas the technique is used in, with it highlighted
  (`?hl=contrib&tech=<id>`).
- Plain-text labels (page titles, drawer, tooltips) use Unicode sub- and superscripts where a
  character has one ($\pi_{3,2}(\mathbb{1})$ → π₃,₂(𝟙)); on `/open/` a title that already ends in
  its status gets no second badge, and open cells list all bases they hold over in one row.

### 13.10 Tables keep their original sources (Konrad, 2026-12-04)

Konrad: when a table is ingested, ingest the original sources as well whenever possible, or at least record the
original attributions. More than one source is fine: older sources tend to give the original attribution, more
recent ones are more readily available or come with a nicer exposition.

So a table (and, where the attribution differs, a single cell) carries several citations, each with a role:
the source the values were **transcribed from** (read at its locator; this is what `citation_checked` refers to),
the **original** computation or proof (read there when it can be obtained; otherwise recorded with the source and
locator that gives the attribution), and optionally an **exposition** or a later **confirmation**. An attribution
taken at second hand says so; it never raises the verification level. The two Toda tables are the first to be
brought up to it (TODO).

As built (2026-12-04): every citation may carry `role` (`transcribed_from`, `original`, `exposition`,
`confirmation`; absent: not said) and `second_hand: true` (the attribution is taken from another source, this one
not read). A table cell may carry its own `citations` where its sources differ from the table's (the
references and locators below show the shape only):

```yaml
- id: toda_unstable_table
  citations:
    - {ref: Hatcher2000, locator: 'the table of π_i(S^n)', role: transcribed_from}
    - {ref: Toda1962, locator: 'Ch. XIV', role: original}
  cells:
    - source: {i: 6}
      target: {n: 3}
      value: {latex: '\mathbb{Z}/12', plain: Z/12}
      citations:
        - {ref: Serre1951, locator: 'Ch. V, Prop. 4', role: original, note: 'the 3-part'}
        - {ref: Toda1962, locator: 'Ch. XIII', role: confirmation, second_hand: true}
```

- **E088** a citation both `transcribed_from` and `second_hand` (what the values were read off has been read).
  **E089** an item at `citation_checked` whose own citations are all second hand. E014 for unknown references in a
  cell's citations. The cell's citations do not change the table's verification level, which stays the table's.
- Shown with every citation list ("(original; second hand, not read)"), in the drawer ("Sources of this cell"), in the
  note column of the table page, and under "Cited by" on `/refs/` (as the table).
- **Sources not yet seen** (Konrad, 2026-12-06): a reference of which no version has been read, because no copy is at
  hand, carries `not_seen: {wanted, searched}`: what reading it would settle, and where and when it was looked for.
  Every citation of it is `second_hand` (**E091**). `/refs/` lists these works in a section of their own below the
  references ("Sources not yet seen"; those that nothing cites are named apart), with a badge in the list, so that a reader with access can help. The flag is
  dropped once a copy has been read.

### 13.11 Localized values (Konrad, 2026-12-04; implemented the same day)

Konrad: "Yes, enter 2-complete values with a note" (ℂ-motivic and $C_2$-equivariant stems from the Adams
spectral sequence), as earlier for the values over $\mathbb{F}_q$ with the characteristic inverted. A note alone
let such a value pass for an integral one (in Lean, in the resolver, in comparisons), so it is marked in the data:

- **Field** `localization` on an entry, table, family or rule, or on a base (`vocabularies.bases`), when every value
  there is localized: `{kind: completion, at: <prime>}` (the groups of the sphere completed at $p$; the
  $H\mathbb{F}_2$-nilpotent completion of the motivic Adams spectral sequence counts as completion at 2 only over
  the fields where it is one, see "Which completion" below) or
  `{kind: inversion, at: char}` (the exponential characteristic of the base inverted; since 2026-12-21 also at a list of primes, §13.41), or, since 2026-12-05,
  `{kind: rationalization}` (the groups tensored with $\mathbb{Q}$, no `at`, §13.20), with an optional `note`.
  A candidate is localized when its item or its item's base is. The value is written as the localized group
  itself: `Z_2` for $\mathbb{Z}_2$ (a built-in atom, §15.2), `Z/8` for the 2-part of $\mathbb{Z}/24$, `0` when the
  localized group vanishes.
- **Resolver**: a localized candidate ranks below every integral one on the same cell and base, whatever its
  origin, so the cell's main value is integral wherever an integral value is known; between localized candidates the
  usual order holds. Ranking only orders the values; none is dropped (Konrad, 2026-12-04: "Why does anyone have to
  'win'? Can we not have both?"): the bundle keeps, per cell, level and base, every other value known there, best
  first (`others`, `model.ranked`).
  Transport along an isomorphism keeps the localization; along an isomorphism that holds only after a completion
  or rationalization, the value is brought to that localization first (§13.19); no ℓ-completion is made of a
  localized value; a cell symbol (`pi^s_k`) is never resolved to a localized value.
- **Comparison**: the same localization compares as usual; an integral value is completed at $p$ before it is
  compared with a value completed at $p$ ($\mathbb{Z}\mapsto\mathbb{Z}_p$, $\mathbb{Z}/q$ kept for $q$ a power of $p$
  and dropped otherwise), so `Z/24` agrees with a 2-complete `Z/8` and disagrees with `Z/4` (**W068**). Different
  localizations, an inverted characteristic (the prime is the base's, not a number), free text or opaque summands
  are not compared (an inverted characteristic is, since §13.15, on bases that fix it). An integral vanishing rule still applies to a localized value (0 localizes to 0); a localized
  one does not apply to integral values.
- **Lean**: a localized item has no statement (its values are not those of the integral groups the placeholders
  name); `lean.py` lists it as skipped. Except in the classical atlases (2026-12-07, §5.7): there the cell completed at
  $p$ is `TensorProduct ℤ G ℤ_[p]` and the rationalized one `TensorProduct ℤ G ℚ`.
- **Grid**: a localized main value shows a small mark at the bottom left, `∧₂` (completed at 2) or `[1/p]`
  (characteristic inverted), explained in the legend, in the cell's label for screen readers, in the drawer
  ("Localized") and on the item's page next to its base. A cell that has an integral value and also a localized one
  shows both: the integral value as before and, as a small second line, the best localized value with its mark
  (`∧₂ ℤ/8`; `grid-core.js` `secondValue`); the drawer lists every value known on the cell and base ("All values
  here": value, localization, status, verification, source), the main one first. Grids with other coefficients
  (ℚ, ℤ₍ₚ₎, ∧ₚ, [1/char]), and the values the atlas computes for them: §13.15.
- **Validator**: **E034** a misplaced localization (completion at a number that is not a prime; given on an item
  whose base is localized already; a base specializing one with another localization), **E035** `Z_p` in a value
  of an item that is not completed at $p$ (so $\mathbb{Z}_2$ never passes for an integral value), **W068** above.
  Two explicit values on one cell and base are a conflict (E060) only when their localizations agree.
  The same holds for a family against an entry or table cell: E062 (zero against nonzero) and W063 only when the
  localizations agree; otherwise the integral side is localized first (W068 if they then differ), and an open
  integral family (`?`, nonzero) says nothing about a localized $0$ (the case of an open integral family known to contain
  $\mathbb{Z}/2$ against a 5-primary table, A-31 of the literature campaign). Since 2026-12-24 a family is also compared
  with the zeros of vanishing rules (E061) and of other families (E062), one finding for each pair, where its value is
  certainly not $0$: a concrete summand, or an integral sheaf $\KMW_n$, $\GW$, $\W$, $\KM_n$. A group that is only
  named, as $K^{(1)}_2\otimes\mathbb{Q}$, may be $0$. The cross-atlas checks (W065) and the
  exponent rules (E069) localize the same way; the map-rule checks E085 and W086 use integral values only.
- **Which completion** (2026-12-04, from the literature lanes; the theorem not yet read for the atlas): the
  $H\mathbb{F}_2$-nilpotent completion that the motivic Adams spectral sequence converges to is the 2-completion
  only over fields $F$ with $\operatorname{cd}_2(F[i])<\infty$ (Hu–Kriz–Ormsby 2011, Theorem 1, as the lane reports
  it); over other fields it is the $(2,\eta)$-completion. So `{kind: completion, at: 2}` is right for Adams
  spectral sequence values over $\mathbb{C}$, $\mathbb{R}$, finite fields, $p$-adic and number fields (where
  $\operatorname{cd}_2(F[i])$ is finite), and wrong where it is not; the note says which. A field for the
  $\eta$-completion, `{kind: completion, at: 2, eta: true}`, compared with nothing integral, came on 2026-12-11
  (§13.29).

### 13.12 Map rules that constrain without an isomorphism (2026-12-04)

Some results (Landweber's on the $C_2$-equivariant forgetful and fixed-point maps, as the literature lane reports them)
say of a map only that it is nonzero, or that its image is divisible: two more map-rule properties. The example shows
the shape only; its regions and multiples are not checked against the paper.

```yaml
- id: landweber_forgetful_nonzero
  title: The forgetful map on the coweight-zero stems is nonzero
  map: underlying_c2_stable
  where: s == w and (s % 8 == 1 or s % 8 == 2 or s % 8 == 3 or s % 8 == 7)
  property: nonzero
  ...
- id: landweber_fixed_point_image
  title: The fixed-point degree is a multiple of b_n
  map: fixed_points_c2_stable
  where: s == w and s > 0
  property: image_in
  image_in: {multiple: 'landweber_b(s)'}   # an integer or an expression in the source coordinates
  ...
```

- `nonzero`: the map is not zero on any cell of the region. `image_in: {multiple: n}`: its image lies in $n\cdot B$,
  $B$ the target group ($n\mathbb{Z}$ for $B=\mathbb{Z}$); $n$ is evaluated per cell and recorded on the edge.
- Neither carries a value: transport uses only `iso` and `completion`. An `iso`, `surjective` or `split_surjective`
  that holds only after a completion (§13.19) does not count for E085: the map need not be onto integrally.
- Checks, one finding per map rule: **E085** a nonzero map whose source or target is $0$ there, or that an entry's
  implication calls `zero`; an `image_in` with $n>1$ on an edge where an unqualified `iso`, `surjective` or
  `split_surjective` holds onto a nonzero target; since 2026-12-17 also an `injective`, `surjective` or `split_surjective` between two known
  groups that have no such map (rank, order, exponent, number of generators at each prime, as for the sequences of §13.33). **W086** an `image_in` whose target is known and is not $\mathbb{Z}$.
  **E050** `image_in` missing or on another property, a multiple that does not compile or is below 1 in the region.
  Localized values are not used (a group that vanishes after completion need not vanish).
- Shown on `/maps/` (property and $n$), in the drawer ("image in 16ℤ by …") and on entry pages. Lean (`Maps.lean`):
  `f ≠ 0` and `∀ x : A, ∃ y : B, f x = (n : ℤ) • y` for the map `f`; a multiple with a function (`landweber_b`) has
  no Lean rendering yet (skip category `expression`).

### 13.13 Problems with a history (2026-12-04)

The telescope conjecture, the nilpotence conjectures and the Kervaire invariant problem have no cell, and most of them
are no longer open; as notes on cells they had no status and no history. A top-level collection `problems`:

```yaml
problems:
  - id: telescope_conjecture
    title: Ravenel's telescope conjecture
    status: refuted                     # open | proved | refuted | partly
    statement: >-
      For a finite p-local complex of type n with a v_n-self-map, the telescope has the Bousfield class of K(n).
    history:                            # oldest first; each step with a located source
      - {date: 1984, event: stated, ref: Ravenel1984, locator: '10.5 (p. 404)'}
      - {date: 1984, event: 'true for n = 1', ref: Ravenel1984, locator: 'Theorem 10.12 (p. 409)'}
      - {date: '2023-10', event: 'false for every prime and every n ≥ 2', ref: BurklundHahnLevySchlank2023, locator: 'Theorem A'}
    about: [{atlas: classical_stable}, {atlas: classical_stable, source: {k: 126}}]   # atlases or cells
    verification: {level: unverified}
    added: '2026-12-04'
```

- `status` is the problem's own (`partly`: settled in some cases, e.g. some primes or heights, open in others), not
  the five statuses of values. `date` is a year (integer) or `YYYY`, `YYYY-MM`, `YYYY-MM-DD`. `second_hand: true`
  marks a step known only from `ref`, which reports it (the original not read).
- Ids share one namespace with the other items (E020). Checks: E014 unknown reference in a step, E023/E025 `about`,
  E045 verification, E046 the statement at most 160 words and briefly quoted (as notes), **W087** steps not in the
  order of time. No Lean, no values, no transport.
- `/open/` begins with a table of the problems that are open or partly settled (Konrad, 2026-12-23): problem, theory, `asked`, year of
  the last step, `remaining`; their statements and steps follow below. The settled ones are on `/open/solved/`, and `/open/` keeps one
  line and the old anchor for each. `asked` ("Minami, 1995") and `remaining` (what is left, in one phrase, no more than the statement
  says) are optional in the schema; a test wants `remaining` for every problem not settled; the drawer of a cell an `about` names shows the problem ("Problems about this cell"); `/refs/` counts them
  under "Cited by". Contributions may add or replace them (`collection: problems`).

### 13.14 Mistakes in the literature (Konrad, 2026-12-04; implemented the same day)

Konrad: "Maybe we should record a site 'mistakes in the literature' where we take in all misprints and other minor
mistakes or disagreements where it is yet unclear who is right." Implemented as top-level `errata`, modelled on the
notes (§13.7):

- **Item** `{id, kind, title, statement, correction?, sources, about?, resolution, atlas_choice, verification, added}`.
  `kind` is `misprint` (an obvious typo; the source's own text, or its authors, settle it), `error` (a wrong statement, with the reason it
  is wrong), `gap` (a step of a proof that fails; the theorem stands, or was not examined again), `superseded` (a computed value that later
  work corrected), `disagreement` (sources disagree and it is unclear who is right), `citation` (a wrong attribution or
  locator) or `unclear` (shown as "Didn't understand", below). `sources` are `{ref, locator, says}`, `says` a short paraphrase of what the source says there. `about` names
  cells as in notes (`{atlas, source, target?}`; without `target`, every target). `statement` (Markdown with TeX) says
  what is wrong or in dispute; `atlas_choice` what the atlas enters and why.
- **The line to correct** (Konrad, 2026-12-23): `correction: {ref, place, printed, correct}` says what to change in one's copy of the paper; `ref` is
  one of the `sources`. Absent where there is no such pair: gaps in proofs, questions, open entries. The title says it too: "paper, place: X should be Y".
- **States**: `resolution: {state, basis?, text, by?}` with `by` a list of `{ref, locator}`. `open`: it is not settled who is
  right (or what was meant); `resolved`: it is settled, `by` names what settles it, and `basis` says on whose word: `authors` (a later text by
  the authors or some of them), `other` (another source), `source` (the paper itself: another line of it contradicts the slip) or `atlas` (the
  atlas's own argument, which no source read states). The page and the drawer show the basis in place of "resolved". One entry of
  that last kind stays `open`, under the name of the author whose table it disputes: `gi_bi_two_extension_stem_15_coweight_7` (Mahowald 1967).
- **Didn't understand** (Konrad, 2026-12-07: what needs a real expert is recorded "completely in the atlas", under
  Dissent (now Corrections), in a category "didn't understand"). `kind: unclear` is a passage the atlas could not settle by reading it at
  its locator on the page (not a garbled text layer: that is read on the page image first): a probable misprint whose
  correction is not certain, a statement with two readings, an index or convention the atlas cannot translate with
  confidence, a step it could not follow. `statement` says what is unclear and the possible readings, `sources` the
  places read (one is enough), `atlas_choice` what the atlas enters meanwhile (often the cautious reading, or nothing).
  It stays `open` until an expert or a later source settles the reading, then `resolved` with `by`; if the resolution
  shows what it was, the entry takes that kind (Konrad, 2026-12-10: an identified typo belongs under misprints, not under
  a resolved "didn't understand"), `misprint`, `error`, `citation` or `disagreement`, its `statement` says what is wrong
  rather than asking, and its verification note keeps when it was `unclear`. These are the
  questions the literature campaign used to leave for Konrad (`needs_konrad`); a verifier records them here instead.
- **Scope**: the collection holds mistakes in the literature, and passages of it not understood, only. A mistake of the atlas itself is corrected in the item and in
  `docs/VERIFICATION.md`; if a public value or rule changed, the same commit adds a line to `web/content/corrections.md` (what, was, is, since and why),
  which stands first on `/corrections/` (Konrad, 2026-12-23). A web table that is not literature gets an erratum only with a reference
  record of its own.
- **Verification** as for results: `citation_checked` only when both sides were read at their locators (logged in
  `docs/VERIFICATION.md`); a step the atlas draws itself is said in the verification note. Nothing here belittles the
  authors: the wording states what the sources say, not who erred.
- **Validator**: E014 (references in `sources` and `by`), E023/E025/E030/E032 (cells of `about`: known atlas, its
  index names, valid, inside the display window), E045, E046 (quotations of at most 15 words in `says`, `statement`,
  `resolution.text`, `atlas_choice`), E020 (ids shared with items and notes), and **E048**: a disagreement with fewer
  than two sources, a resolved erratum without `by` or `basis`, an open one with `basis`, a `correction` of a paper that is not among the `sources`, or a resolved misprint whose `by` cites none of its sources (an author's personal communication counts when it is one of
  the sources).
- **Contributions**: `apply_contribution` adds and replaces items of `errata` like the other collections (§14.2).
- **Site**: `/corrections/` ("Corrections", in the main navigation; Konrad, 2026-12-23: "Dissent can be renamed to Corrections"; before that `/dissent/`, renamed from "Mistakes in the literature" by Konrad, 2026-12-04: "instead of errata or mistakes call it \"Dissent\""): since 2026-12-23 four
  sections: the atlas's own corrections; the open entries; the corrections as a table by paper (paper and place, printed, should be, how we
  know), each line leading to the page of the entry with its argument (§13.50); the settled entries without such a line. An entry has its sources with their locators linked to
  `/refs/`, the cells it is about, the resolution, the atlas's choice, and a link to the form by which an author can object. The drawer of a cell named in `about` shows one
  line per erratum, linked there; `/refs/` says "Errata here: N" under each reference named in an erratum.

### 13.15 Coefficients view (Konrad, 2026-12-04; implemented the same day)

Konrad: "Why does anyone have to 'win'? Can we not have both?" (on a localized value hidden behind an integral one, now
shown beside it, §13.11), and he wants "a toggle" to rationalize, localize and complete the groups at primes, in addition
to bases. The explorer's console has a row *Coeff.* next to *Base*: **ℤ** (integral, the default) · **ℚ** · **ℤ₍ₚ₎** ·
**∧ₚ** · **[1/char]**, with the prime $p$ chosen beside it from 2, 3, 5, 7, the primes a localized value of the data is
completed at, and the primes that divide a torsion group of the atlas. The view is kept in the address bar like the
others (`?coef=Q|loc|comp|inv`, `&p=3` for ℤ₍ₚ₎ and ∧ₚ). `[1/char]` is offered only on atlases with a base that fixes its
characteristic.

In a view other than ℤ every cell shows, in this order of preference:

1. **Proved**: a value of the cell whose localization marker (§13.11) matches the view: `{kind: completion, at: p}` for
   ∧ₚ, `{kind: inversion, at: char}` for [1/char], and, since 2026-12-05, `{kind: rationalization}` for ⊗ℚ (§13.20).
   The data has no marker for ⊗ℤ₍ₚ₎ (yet), so that view has no proved values. Shown as entered, with the view's mark at
   the bottom left.
2. **Computed by the atlas**: the group functor applied to the cell's integral value, only where that is legitimate:
   the integral value is a finitely generated abelian group given explicitly (ℤ, ℤ/n, sums, powers; family values
   evaluated per cell; cell symbols such as `pi^s_3` resolved to integral values of their cells, as W065 does). Then
   $\otimes\mathbb{Q}$ ($\mathbb{Z}\mapsto\mathbb{Q}$, torsion $\mapsto0$), $\otimes\mathbb{Z}_{(p)}$ and
   $\otimes\mathbb{Z}_p$ (the $p$-completion of a finitely generated group: $\mathbb{Z}\mapsto\mathbb{Z}_p$,
   $\mathbb{Z}/n\mapsto\mathbb{Z}/p^{v_p(n)}$), and $\otimes\mathbb{Z}[1/c]$ for the characteristic $c$ the base fixes
   (field `characteristic` of a base: `0`, a prime, or `{at_least: n}` for an unknown prime $\geq n$; $\mathbb{F}_q$ with
   $q$ odd has `{at_least: 3}`, $\operatorname{Spec}\mathbb{Z}_{(p)}$ with $p>5$ its residue characteristic,
   `{at_least: 7}`; characteristic 0 inverts nothing). Where the answer depends on the unknown prime (3-torsion over
   $\mathbb{F}_q$) or the base does not fix its characteristic (a perfect field, $\operatorname{Spec}\mathbb{Z}$), nothing
   is computed. Shown in the formula font, written in invariant factors (`ℤ/24`, `ℤ₂ ⊕ ℤ/8`), the view's mark in colour;
   the drawer says "Computed by the atlas" and from which integral value. It is the group functor applied to the group,
   and the group of the localized sphere where localization is exact; for ∧ₚ it is the group of the $p$-completed sphere
   only when the group one degree lower is finitely generated too ($\operatorname{Hom}(\mathbb{Z}/p^\infty,\pi_{n-1})=0$),
   which the drawer says and the atlas does not check.
3. **Nothing computed**, with no integral value at all (a cell that has only a value localized otherwise, say 2-complete
   in the ℚ view): the cell shows nothing in this view, and the drawer says why. Such a value is not shown in the
   integral value's place (Konrad, 2026-12-06: a grey $(\mathbb{Z}/2)^2$ under ℚ "doesn't make sense").
4. **Nothing computed**: for a value that is not finitely generated or not explicit ($\mathrm{GW}(k)$,
   $\mathrm{K}^{\mathrm{MW}}_n(k)$, $\mathrm{W}(k)$, an extension that need not split, `π^s_3 · ?`, `?`), the cell shows the
   integral value, muted, with the mark ℤ; the drawer says why and, for ∧ₚ, that completing the sphere and completing
   that group may differ (the Ext and lim¹ terms of $0\to\operatorname{Ext}(\mathbb{Z}/p^\infty,\pi_n)\to
   \pi_n(X^\wedge_p)\to\operatorname{Hom}(\mathbb{Z}/p^\infty,\pi_{n-1})\to0$). No computed value.

Where a proved and a computed value meet, they are compared as W068 compares them (§13.11); if they differ, the cell
carries ⚠ and the drawer a warning. W068 now also covers values with the characteristic inverted: such a value is
compared with the integral one inverted at the characteristic of every base the two share that fixes it (`Z/24` over
a field of characteristic 2 agrees with an inverted `Z/3`; over $\mathbb{F}_q$, `Z/8` differs from an inverted `Z/4`,
`Z/24` against `Z/8` depends on $p$ and is not compared). **E034** also reports a base `characteristic` that is neither 0
nor a prime.

- **Data and code.** The bundle carries, per shown value, its structured form `fg`: `[rank, torsion prime powers]`
  (`[…, primes of the ℤ_p]` for a $p$-adic value), only for explicit finitely generated groups
  (`scripts/atlas/coefficients.py`; about 1 MB more in a 35 MB bundle, 0.3 % more site). The functors, the rendering and
  the comparison run in the browser on that form (`web/assets/coef.js`); the cases both halves must agree on are in
  `tests/fixtures/coefficients.json`.
- **Display only.** Computed values are not statements: no Lean, no transport, no validator finding of their own
  besides W068.
- **Not in the toggle.** Inverting an element ($\eta$, $\rho$, $\tau$) or completing at $(2,\eta)$ changes the object,
  not the coefficients of its groups; such theories belong to atlases of their own, later, joined to these by maps.

### 13.16 The η-periodic atlas (Konrad, 2026-12-05)

Konrad asked whether any of the "Beyond the atlas" results should become an atlas of its own; of the six, the
$\eta$-periodic stems were recommended and he agreed ("start the η-periodic atlas"). The others stay notes, or wait to
become bases or localizations of the motivic stable atlas (real closed fields; $\mathbb{Z}[1/2]$ at 2; completion at
the characteristic).

- **Atlas** `eta_periodic` (kind `eta_periodic`, path `/eta-periodic/`): the groups $\pi_m(\mathbb{1}_k[\eta^{-1}])$
  of the $\eta$-periodic motivic sphere. Since $\eta\colon\mathbb{G}_m\wedge\mathbb{1}\to\mathbb{1}$ is inverted,
  $\pi_{s,w}(\mathbb{1}[\eta^{-1}])$ depends only on the Milnor–Witt stem $m=s-w$; the atlas has the one index $m$ and a
  grid of one row per base, like the classical stable atlas. In Bachmann–Hopkins' notation (§2.4.2, §2.4.7) the group is
  $\pi_m(\mathbb{1}[\eta^{-1}])_0(k)=\pi_{m,0}$, and $\pi_m(-)_j$ does not depend on $j$.
- **Bases**: those of the motivic stable atlas that are fields of characteristic $\neq2$ (perfect $k$ with the
  requirement $\operatorname{char}k\neq2$, characteristic 0, $\mathbb{C}$, $\mathbb{R}$, number fields, $\mathbb{F}_q$).
  Bachmann–Hopkins need no perfectness; the atlas's general base is perfect, which only narrows the claim. The
  algebraically closed base is left out: it does not exclude characteristic 2. A map may now list the source bases
  on which it exists (`bases`); E024 checks those against the target atlas.
- **Map** `eta_periodization` (kind `eta_periodization`, motivic stable → η-periodic, same base):
  $\pi_{s,w}(\mathbb{1})\to\pi_{s-w}(\mathbb{1}[\eta^{-1}])$. Where Ormsby–Röndigs prove it an isomorphism
  (`or_eta_periodic_witt`'s range: characteristic 0, finite cohomological dimension, $-1$ a sum of four squares,
  $w\geq\max\{3m+5,4m\}$), a map rule could say so; not yet, because the two sides' values are written differently
  ($W$ against $W[1/2]\otimes\pi^s_m\oplus W/2^{\nu}$, equal only under that hypothesis) and W065 would compare them.
- **Values**: Bachmann–Hopkins, Theorem 8.1, over every field of characteristic $\neq2$: $W$ in stem 0;
  $W[1/2]\otimes\pi^s_m\oplus\operatorname{coker}(8n\colon W_{(2)}\to W_{(2)})$ in stem $m=4n-1>0$;
  $W[1/2]\otimes\pi^s_m\oplus\ker(8n\colon W_{(2)}\to W_{(2)})$ in stem $m=4n>0$; $W[1/2]\otimes\pi^s_m$ otherwise
  (so $0$ for $m<0$). The cokernel is $W\otimes\mathbb{Z}/2^{\nu_2(8n)}$, the kernel the $2^{\nu_2(8n)}$-torsion of $W$.
  New symbols: $W[1/2]\otimes\pi^s_m$ (`W_half_pi_s`), the $N$-torsion ${}_N W$ (`W_tors`), the odd part
  $\pi^s_m[1/2]$ of a classical stem (`pi_s_odd`). Over $\mathbb{C}$ ($W=\mathbb{Z}/2$) and $\mathbb{R}$ ($W=\mathbb{Z}$)
  the families are written out, as specializations that the source does not print: `unverified` with that reason until
  the specializations are checked. The display window is fixed at stems $-1$ to $24$: every stem has a value, so the
  build's widening to the first open column does not apply. The expression language gains `two_part(n)`, the largest power of 2 dividing $n$.
- **Lean**: `EtaPeriodicPi k m : AbSheaf k`, a definition since 2026-12-15 (§5.1, the thirtieth part); statements generated like the motivic stable ones.
- **Not yet**: the history before Bachmann–Hopkins (Guillou–Isaksen and Andrews–Miller over $\mathbb{C}$, Guillou–Isaksen
  over $\mathbb{R}$, Wilson over $\mathbb{Q}$ and fields with $\mathrm{cd}_2\le2$, Ormsby–Röndigs) as confirmations, read at
  their locators; the real realization $\mathbb{1}_{\mathbb{R}}[\eta^{-1}]\to\mathbb{S}[1/2]$ ($\eta\mapsto\pm2$) as a map
  to the classical stable atlas; Röndigs' vanishing in stems 1 and 2 as a confirmation.

---

### 13.17 Machine efforts: formalizations and computational tools (Konrad, 2026-12-05)

Konrad, after a report on the Lean side: the end goal is the whole atlas checked in Lean; where it is really cheap,
the atlas gives full mathlib-based proofs itself. Until then it records what exists, to coordinate rather than
duplicate: what has landed in mathlib, who works where on what, and formal work in other proof systems (homotopy type
theory in Coq/Rocq and Agda, Cubical Agda), which a translation to mathlib can follow. Computational tools (Ext
programs, spectral-sequence calculators, effective homology) are recorded the same way, since much of the atlas was
computed by machine and such programs may later be extended to give more. 𝔸¹-homotopy theory is not formalized here.

- **`efforts`** (top level): one record per formalization or tool: `kind` (`formalization` | `tool`), `system`
  (mathlib, a Lean 4 project, Lean 2/3, Coq/Rocq and its HoTT library, UniMath, HoTT-Agda, agda-unimath, Cubical Agda,
  Arend, Rzk, Isabelle, another prover; `program` for tools), `status` (in mathlib, pull request open, complete, in progress,
  announced, abandoned; tools: available, not maintained), `what` it states or computes, `where` (URLs, with
  declaration names), `people` as publicly credited, `about` (atlas item ids), `notions`, `translatable.to_mathlib`,
  for tools `range`, `language`, `license`, `maintained`, `extend`; and `checked` (date, by, sources read). A record
  states what its sources say on that date; it is never a proof of an atlas value, and a value computed by a program
  enters the atlas only through the publication that reports it.
- **`formalization_targets`**: atlas statements offered to formalization and autoformalization groups: well posed
  with mathlib's own definitions (no placeholder of `Core.lean`), with `why` they are within reach, what they `need`,
  and a rough `difficulty`. Since 2026-12-23 a target names its one Lean statement by key (`statement`) and says what is `missing`;
  a target without `statement` needs mathlib only and stands in a list of its own. The site refuses an open target whose item has a proved
  companion and no `note`.
- **Validation**: E090 for an effort or target naming an unknown item; E014 for an unknown reference; the schema ties
  `kind` to `system` and `status`.
- **Site**: `/lean/` gains "In mathlib and on the way" (Lean 4 efforts), "Targets" (until 2026-12-23 "Targets for autoformalization"; also as
  `/lean/targets.json`, with the generated Lean statements and the sources) and, at the bottom, "Other proof
  systems", since 2026-12-16 in three groups: HoTT first, older Lean, other; a new page `/tools/` lists the tools (since 2026-12-22 `/tools/others/`, since 2026-12-23 in tables by task, each under its main one: `TASKS` in `web/site/efforts.mjs`); an item's Lean section links the efforts about it.
- **Since 2026-12-16** every notion of a statement is a definition, and the site does not speak of placeholders any more (Konrad);
  `web/build.mjs` refuses to build when `lean.json` lists one. The generator and the audit still know the concept (§5.6).
- **Later** (Konrad: wanted, not now): a public Lake package, an axiom-free library separate from the placeholders, an
  honest definition of the classical stable stems, and algebra around $GW$, $W$, $K^M$, $K^{MW}$.

### 13.18 p-adic fields (Konrad, 2026-12-05)

Konrad approved a base for $p$-adic fields (Ormsby 2011 computes the 2-complete motivic stems over them, as bounds
and in terms of the size of the residue field).

- **Base** `p_adic_field`: a finite extension $F$ of $\mathbb{Q}_p$; properties field, perfect, char 0, infinite,
  `p_adic`; characteristic 0; it specializes `char0_field`, so every item over fields of characteristic 0 without
  further requirements applies there. No complex or real embedding: no realization evaluates there. On the motivic
  stable atlas only.
- **Odd residue characteristic** is a requirement of the items, not part of the base: `residue_char_odd`, satisfied
  by no property. As with `q_1_mod_4` over $\mathbb{F}_q$, such an item applies to `p_adic_field` itself and to no
  other base.
- **Properties** (2026-12-08): `cd_le_2` and `nonreal` are satisfied by `p_adic`, after a review of the items that
  require them (all from Ormsby–Østvær 2014 or Ormsby–Röndigs–Østvær 2017, whose hypotheses cover $p$-adic fields).
  Sources: Ormsby–Østvær name local fields among the low-dimensional fields (arXiv 1310.2970v2, abstract), and
  low-dimensional fields of characteristic $\neq2$ are nonreal (their Theorem 6.2). `finite_cd_level_4` is not
  given: that $-1$ is a sum of four squares in $F$ is true but not stated in a source read for the atlas.
- **Values**: Ormsby's values depend on the residue field ($\nu_2(q-1)$ and similar), so they can enter only as
  bounds or opaque symbols, 2-complete (§13.11; over $p$-adic fields $\operatorname{cd}_2(F[i])$ is finite, so the
  $H\mathbb{F}_2$-nilpotent completion is the 2-completion). None is entered yet; the literature campaign enters them
  after reading the source. A Lean binder for the base is not needed until an integral item lives there.

### 13.19 Map rules after localization (Konrad, 2026-12-05)

Many comparison theorems hold only after completion: Dugger–Isaksen's $\mathbb{R}$-motivic to $C_2$-equivariant
isomorphism is one of 2-completed stems. Written as a `qualifier` in words, such a rule carried nothing. Now:

- **Field** `localization` on a map rule or on an entry's implication, as on items (§13.11): `{kind: completion, at:
  p}` or `{kind: rationalization}`. Only on `iso`, `injective`, `surjective` and `split_surjective`. A `qualifier` stays
  free text for what is not a completion at a prime or a rationalization (the completion at 2 and $\eta$ of
  Belmont–Guillou–Isaksen) and still blocks transport.
- **Transport.** Along a proved isomorphism after localization, a value is brought to that localization before it is
  carried (`localize_nf`, shared with W068): $\mathbb{Z}/24$ arrives as the 2-complete $\mathbb{Z}/8$, marked ∧₂, and
  ranks below every integral value. A value that is not concrete (opaque summands, free text, `?`) or is localized
  otherwise is not carried. An integral candidate never comes from a localized isomorphism. Where an integral and a
  localized isomorphism both hold on an edge, the integral one is used.
- **Assumption.** For completion at $p$ the atlas computes $A\otimes\mathbb{Z}_p$ of the integral group $A$. That is
  the group of the $p$-completed sphere only when the group one degree lower is finitely generated (§13.15): the same
  assumption W068 makes. The rule's citation is to the completed statement; the atlas's step is this computation.
- **Checks.** W065 and W066 compare the two cells of such an edge after bringing both values to the rule's
  localization (a 2-complete $\mathbb{Z}/8$ agrees with an integral $\mathbb{Z}/24$). The map-rule checks E085 and
  W086 do not use a localized isomorphism or surjection. **E081**: a localization on a map rule or implication that is an
  inversion (of which base's characteristic?), on a property that carries no value (`completion`, `nonzero`,
  `image_in`, `zero`, `unknown`), or beside a `qualifier`.
- **Data.** `dugger_isaksen_iso`, `dugger_isaksen_inj` and the implication of `motivic_stable_pi_3_2` along the
  $C_2$-realization carry `{kind: completion, at: 2}` instead of the qualifier "after 2-completion".
  `bgi_iso` and `bgi_inj` keep their qualifier "after completion at 2 and η".
- **Display.** `/maps/`, the drawer and entry pages say "(after 2-completion)". **Lean**: no statement (skip category
  `localized`), with one exception since 2026-12-20: an `iso` of the η-periodization out of the stable motivic atlas,
  completed at a prime, on a region closed under $(s,w)\mapsto(s+1,w+1)$ (checked on a box of integer points) is stated
  as $\eta:\pi_{s,w}\to\pi_{s+1,w+1}$ being bijective on the sections of every completion of the sphere
  (`completedEta k S_k s w`, `SH.stablePiEta` at `SphereCompletion k ℓ`): the periodization is the colimit along $\eta$,
  so on such a region it is an isomorphism exactly when $\eta$ is, and that is what the source states
  (`gheorghe_isaksen_eta_local`); the periodization of a completed sphere has no Lean definition.

### 13.20 Rationalized values (Konrad, 2026-12-05)

Some results hold only rationally (Asok–Fasel–Hopkins: rationally, the homotopy of $\mathbb{A}^n\smallsetminus0$ is
motivic cohomology). A third localization kind marks them.

- **Field** `localization: {kind: rationalization}` (no `at`) on an item or a base: every value there is the group
  tensored with $\mathbb{Q}$. Values are written with the built-in atom `Q` ($\mathbb{Q}$; `Q + Q` for
  $\mathbb{Q}^2$, `0` for a torsion group) or with opaque symbols.
- **Terms.** `Q` is a summand of its own in the normal form (`qrank`); it is never integral, $\mathbb{Q}\otimes\mathbb{Z}/n=0$,
  and its ℓ-adic completion is kept opaque. `rationalize` sends $\mathbb{Z}$ and $\mathbb{Q}$ to $\mathbb{Q}$ and torsion to
  0; it gives nothing for opaque, ℓ-adic or $p$-adic summands.
- **Comparison.** As for the other localizations: an integral value is rationalized before it is compared with a
  rationalized one (W068: $\mathbb{Z}\oplus\mathbb{Z}/2$ agrees with $\mathbb{Q}$). **E036**: `Q` in a value of an item
  that is not rationalized. **E037**: a rationalized value with a summand $\mathbb{Z}$, $\mathbb{Z}/n$ or $\mathbb{Z}_p$.
- **Grid.** The mark is ℚ (legend, screen readers, drawer). In the coefficients view ⊗ℚ (§13.15) a rationalized value
  is a proved value; ⚠ where the value computed from the integral one differs. The bundle's structured form of $\mathbb{Q}^r$
  is `[r, []]`.
- Ranked below integral values; no Lean statement (skip category `localized`), except in the classical atlases
  (`TensorProduct ℤ G ℚ`, §5.7). Data: Déglise–Fasel–Khan–Jin's rational
  stems (motivic stable, 2026-12-05); Serre's rational groups on both classical atlases, $\mathbb{Q}$ at $\pi_n(S^n)$ and,
  for $n$ even, $\pi_{2n-1}(S^n)$, $0$ elsewhere (`serre_rational_*`, 2026-12-06), so the ℚ view has a value in every
  classical cell and W068 checks every integral value of those atlases against Serre.
- **Shown in the ℚ view only** (Konrad, 2026-12-06). Outside ⊗ℚ the grid shows no rationalized value: not as a cell's
  value (the next value that is not rationalized takes its place; with none the cell looks empty), not as a second line.
  The drawer lists it among all values. A rationalized value does not fill a column either when the build widens a
  window to its first open column (it would fill every column of the classical atlases); the motivic stable window,
  which rationalized values had widened to stem 64, keeps 64 as its configured end.
- **Does not block.** A rationalized value does not count as "a value there" for the rules that fill only empty cells:
  transport along an isomorphism, ℓ-completion along a map, and direct-sum rules fill a cell whose only value is
  rationalized (`_rational` in `scripts/atlas/model.py`).
- **Nor does any other part of a group**, since 2026-12-23: along an isomorphism without localization the whole group is
  carried also into a cell that has only a localized value (`_gives_more`). $\pi_{50}(S^{26})$ showed only the 2-primary part
  of a table, although it is stable and $\pi_{24}^s$ is known. The localized value stays in the drawer.

### 13.21 A completed base filled from the integral one (Konrad, 2026-12-06)

Konrad found the 2-primary base of the classical atlases empty below stem 20 ("I thought we could infer values from the
base spaces easily"): it showed only values a source states 2-primarily, while Toda's tables up to stem 19 are integral.
He chose to fill it (option (a), over folding the base into the ∧₂ toggle).

- A base whose `localization` is `{kind: completion, at: p}` in an atlas that also has a base without localization (the
  2-primary base and `integral` of the two classical atlases) shows, in each cell with no value of its own, the
  $p$-completion of that cell's explicit integral value: computed by the atlas exactly as the ∧ₚ view computes it
  (§13.15, item 2), drawn as such (formula font, mark ∧ₚ in colour), the drawer naming the integral value and its source.
  A value of the base's own always wins; W068 already compares it with the integral one.
- Only in the views ℤ and ∧ₚ (the same $p$); in another coefficients view the base shows only its own values.
- Display only, like every computed value: no statement, no transport, no Lean. The base stays what its description in `data/atlas.yaml` says (not a
  specialization of `integral`, no map evaluates there).
- **Code.** `fillBases` (web/site/console.mjs) gives the page `fill = {base: [from, p]}`; `cellShows` (web/assets/grid-core.js)
  decides per cell what the grid shows (§13.20, this section); tests in `web/test/grid.test.mjs`.

### 13.22 Subnavigation, and wild guesses on `/open/` (Konrad, 2026-12-06; implemented the same day)

- **Subnavigation.** The long pages `/open/`, `/lean/`, `/notes/` and `/dissent/` start, right below the main menu, with
  a subnavigation in the console's look (§6.3, `nav.lcars`): rows with a caption and rounded buttons, a second line
  saying what or how much is there, atlas buttons with their sign (§13.30). It holds plain links to the page's own sections
  (anchors), so it works without JavaScript and with the keyboard; it is a `<nav>` with its own label, each row a list;
  nothing in it is pressed or current, except beside the folded pages of §13.31. Rows wrap on a phone; the colours are the site's, light and dark. `/open/`: the
  three parts and the atlases with open cells; `/lean/`: its sections and the atlases; `/notes/`: the three chapters
  (formerly a plain list); `/dissent/`: open and resolved, by kind. Code: `subnav()` and the `sub` option of `page()` in
  `web/build.mjs`; Playwright test `subnavigation on …` (no JavaScript, every anchor lands, Enter, phone, dark).
- **Wild guesses on `/open/`.** Each open cell without a value (`open_unknown`) shows, in its own column, the wild guess
  the explorer's drawer shows for it (§6.3): the same `guessFor`, the same reason, per base, bases with the
  same guess on one line. Muted, in a dashed outline, with the die ⚂ and the words "wild guess, not mathematics", never
  in the colours of a value; a conjectured cell has a value and gets none. The rule is that of §6.3: the best-ranked link
  with a value (a conjecture first, then a link at the same base, then stabilization before realizations), else ℤ/2.
  So where every other atlas says 0, the guess is 0 ($\pi_{2,2}(S^{3,2})$ over Spec ℤ). Display only: no statement, no data.

### 13.23 Pages of sane size (Konrad, 2026-12-06; implemented the same day)

`/` was 20 MB of HTML (`/classical-unstable/` the same again, `/motivic-stable/` 17 MB, 131 pages above 2 MB, `dist/`
416 MB): every explorer page carried its grid's data inline (15.6 MB on `/`, two thirds of it KaTeX markup, about 2 kB
for ℤ/2 ⊕ ℤ/24) and the console's previews (1.7 MB). Now:

- **Simple formulas as plain HTML** (`web/lib/plainmath.mjs`). An inline formula made of letters, digits, Greek
  letters, `\mathbb` `\mathbf` `\mathrm` `\operatorname` `\mathbin`, the usual operators and relations, groups and
  sub- and superscripts is written as text in KaTeX's fonts and classes (`<span class="katex ktx">`), with TeX's
  spaces between atoms, KaTeX's italic corrections and `<sub>`/`<sup>` at TeX's offsets (`style.css`). KaTeX still
  checks every formula (strict); a plain formula is used only if its characters, fonts and scripts are those of
  KaTeX's own MathML for it, else KaTeX's markup (fractions, `\colon`, `\neq`, primes, accents, display math).
  12,422 of 12,774 formulas are plain. Screen readers get the value as plain text (`Z/84 + (Z/2)^2`): the explorer's
  cells had it as their label already, the static table now too, and as visually hidden text for readers that take
  the page's text (a superscript would otherwise be lost there).
- **The grid's data in a module per atlas**, `assets/data/<atlas>[-<sphere>].<hash>.js` (`export default {…}`).
  The table names it (`data-src`); app.js
  imports it relative to itself, so the paths hold wherever the site is copied (M14). The hash of the content in the
  name keeps caches right. `/` and `/classical-unstable/` load the same module. An ES module and not JSON: while the
  write path is off the server's CSP says `connect-src 'none'`, and `import()` needs only `script-src 'self'`.
- **Without JavaScript** the page shows the static table of the default view, each cell linked to its source, as
  before; until the module is loaded the reader sees that table. If loading fails, the page says so and keeps it.
- **The unstable classical atlas to $S^{90}$** (2026-12-25): its table without JavaScript ends at $S^{35}$ and stem 73 (`FIRST_PART`), where the explorer's first drawing ends too: it adds the rest when the reader moves past the edge, asks for the whole grid or follows a link to a cell there; and its open cells are on two pages, up to $S^{24}$ and from $S^{25}$ on (`OPEN_SPLIT`).
- **The check.** `web/build.mjs` fails on an HTML page above 2 MB and on a `data-src` without its module; the
  Playwright test `pages of sane size …` checks the sizes, the shared module and the table without JavaScript.

- **Column widths** (2026-12-16; `fitTables` in `web/lib/tables.mjs`, called for every page). Cells of a `.tablewrap` table may
  break anywhere, so that no URL or Lean name widens the page; the widths therefore come from the build, as `--cw` (rem) on the cells of
  the first row: what the content needs on one line up to about 24 letters, at least 8rem for longer cells, and what is left of the page's
  width, step by step, to the column where it saves the most lines. On a wide screen the sum fits the page (a layout of values may be
  wider); on a phone the table scrolls and no column asks for more than 13rem. A table needs no rule of its own in `style.css`.

### 13.24 Values shown as what they are (UX review 2026-12-06; implemented the same day)

The review found values that read as something they are not. Display only: no value, status rule or verification
level in the data changes.

- **No integral value.** In the ℤ view a cell whose value is localized (a source gives only its $p$-primary part, or
  only $\otimes\mathbb{Q}$) is muted, with its mark (∧ₚ, ℚ, [1/p]) at full size before the value: $\pi_{33}(S^8)$ shows
  "∧₃ 0", not "0". Its drawer says "Value: not catalogued integrally", gives the localized value on its own row with its
  mark and meaning, and the status as that value's ("proved (the 3-complete value)"). A link `#cell=` opens the drawer
  on the value the cell shows (§13.20: outside ⊗ℚ not a rationalized one where another exists).
- **Hypotheses on the base.** An item may need more of a base than the base itself gives (`base.requires`, §2.2). Where
  the base shown lacks one (Atlas.satisfies), the bundle keeps it with the value (`requires`), the drawer's Base row
  reads "perfect field $k$, with char $k\neq2$, $k$ nonreal ($-1$ a sum of squares)" as entry pages do, and the cell
  carries † before its status glyph (legend; screen readers: "only with …"). $\pi_{6,4}(S^{3,2})=\mathbb{Z}/3$.
- **Display form** (`terms.tidy`, applied by `build_browser_data.finish`): the same group, its summands flattened,
  zeros dropped and equal summands merged into one power ($(\mathbb{Z}/2)^3\oplus(\mathbb{Z}/2)^2$ is
  $(\mathbb{Z}/2)^5$); when every summand is $\mathbb{Z}$, $\mathbb{Q}$, $\mathbb{Z}_p$ or $\mathbb{Z}/p^e$, ordered
  $\mathbb{Z}$, $\mathbb{Q}$, then by prime, each prime from the largest exponent down (stem 23:
  $\mathbb{Z}/16\oplus\mathbb{Z}/8\oplus\mathbb{Z}/2\oplus\mathbb{Z}/9\oplus\mathbb{Z}/3\oplus\cdots$); a cyclic summand of
  composite order keeps the order as printed ($\mathbb{Z}/264\oplus\mathbb{Z}/2$). On a group (not a sheaf, not a
  localized value) a value that is a bare cell symbol is replaced by the value its cell holds (the whole value only: in a
  sum the $C_2$ atlases' $\pi^s_k$ marks the summand the fixed point map splits off), through the symbol's
  `cell` in the vocabulary (`cell_resolver`, as the checks resolve it): over ℂ, weight 0 of the motivic stable atlas
  shows $\mathbb{Z}/24$ at $k=3$, read from the classical stable atlas, not $\pi^s_3$. Status and verification are then
  the weaker of the two. The drawer keeps the source's writing ("As printed") and names the cells read ("Read from").
  Links to other atlases show their values in the same form.
- **Invariant factors in the cell** (Konrad, 2026-12-07, `terms.invariant_factors`): where the display form is long by
  prime (every summand $\mathbb{Z}$ or $\mathbb{Z}/n$, some prime with two or more summands, and the invariant-factor
  form has fewer summands), the grid cell shows $\mathbb{Z}^r\oplus\mathbb{Z}/d_1\oplus\mathbb{Z}/d_2\oplus\cdots$
  with $d_{i+1}\mid d_i$, as Toda's and Ravenel's tables write it: stem 23 is
  $\mathbb{Z}/65520\oplus\mathbb{Z}/24\oplus\mathbb{Z}/2$ in its cell. The drawer keeps the form by prime as "Value"
  and names the cell's form on a row "In the grid". The bundle carries it as `cell_latex`, `cell_plain` beside the
  value (`ch`, `cpl` in the page data); the data, the checks and the JSON files are unchanged.
- **Localized values along links** carry their mark instead of "=": "$\pi_{1,-1}(\mathbb{1})$ ⊗ℚ:
  $K^{(1)}_3\otimes\mathbb{Q}$", "∧₂: …". The localization's note is typeset (it may hold TeX). A vanishing is evaluated
  only where the terms know it (a resolved cell, a torsion group tensored with $\mathbb{Q}$); that
  $K^{(i)}_j(k)\otimes\mathbb{Q}$ vanishes for most $(i,j)$ is not in the data.
- **Words.** The classical, $C_2$ and étale atlases have no sheaves: a vanishing there is "zero (a vanishing statement)",
  not "zero sheaf".
- **Code.** `tidy` in `scripts/atlas/terms.py`; `finish`, `display_form`, `link_value` in `scripts/build_browser_data.py`;
  `shownExtras` and `REQ` in `web/site/grid-data.mjs`; `cells.js`, `drawer.js` and `cell-links.js` in `web/assets/`.
  Tests: `tests/test_terms.py` (tidy), `tests/test_display_values.py`, Playwright "values read as what they are".

### 13.25 Citing, and Source / Reliability / Completeness (UX review 2026-12-06; implemented the same day)

From the LMFDB editors and Pieter Belmans in the UX review: cite one object, not only the site; say in the data which
release it is; say per section where the values come from, how far they are checked, and how much is there.

- **One citation format** (`web/assets/cite.js`, used by `web/build.mjs` and `app.js`): a BibTeX `@misc` with the
  authors and title of the atlas from `CITATION.cff` (read by `scripts/build_browser_data.py` into the bundle's
  `citation`, with its `doi` once there is one, M14), the object's title, its address in `\url{}` (`#` and `%`
  escaped), year and month of the build's commit, `version` and a `note` with the release ("unreleased" before the
  first tag) and the commit, and `urldate` (the access date); and the same as one line of text. The HTML carries the
  commit date as the access date; `app.js` puts in the reader's today wherever an element has `data-accessed`, so the
  build stays reproducible.
- **Where:** each item page ("To point readers to this page of the atlas as well", below the sources' BibTeX);
  About, for the atlas as a whole; and the drawer's **Cite this cell** (collapsed, last): the cell by its group in TeX
  (from the KaTeX annotation of the drawer's title), its base and atlas ("$\pi_{6,4}(S^{3,2})$ over $\mathbb{C}$,
  motivic unstable"), its stable address (the sphere's own page, `?base=` unless the default base, `#cell=<id>`), key
  `spheres:<atlas>:<cell id>`, with buttons to copy the BibTeX or the text. The sources come first: the drawer says so.
- **Ids.** Item pages print the item's id in the breadcrumb line (`code.item-id`); `/tables/` prints each table's id
  under its title; a table page gives each value row `id="cell-<cell id>"` and prints the cell id under the group.
- **`atlas.json`** starts with `release` (null before the first tag), `commit` (`+dirty` as in the footer) and `built`
  (the commit date, not the wall clock), then the data; `atlas.schema.json` allows the three (written by the build,
  never in `data/atlas.yaml`), and a test validates the published file against it.
- **Source / Reliability / Completeness** ("About these values", under the grid's legend, `dataBox()` in
  `web/site/about-values.mjs`), all from the data. *Source*: the atlas's tables with cells on the page and the range each covers,
  the number of results used on the page and the works they cite (the first eight by year, linked to `/refs/`), and
  "↔" values carried over along maps. *Reliability*: the atlas's entries, families, rules and tables by verification
  level, and who set the checks ("all by Claude" while that is so, computed as About does). *Completeness*: of the
  cells in the range the grid shows first, those with a value (and how many of them are zero by a vanishing range),
  partial (a value with an unknown part, π^s_n.?), open ("?") and with nothing catalogued, per base and level; `app.js`
  shows the line of the base and level the grid shows.

### 13.26 The cells as data (Konrad, 2026-12-07; `research/archive/data-api.md`)

`atlas.json` holds the items; a cell's value comes only after expansion, rules and transport, so a program reading it
would have to redo the build. The build publishes that result as static files, the atlas's data API: no service, no
key, nothing counted.

- **Files** (`scripts/export_cells.py`, called by `build_browser_data.py`, written to `build/data/`, copied by
  `web/build.mjs`): `/data/cells.json` with every atlas and `/data/<atlas-path>-cells.json` per atlas, the same head
  and layout, the per-atlas file the big one restricted to its atlas. Schema `schema/cells.schema.json`, published as
  `/data/cells.schema.json`.
- **Head**: `release`, `commit`, `built` as in `atlas.json`, then `format_version` (1; raised only when a field
  changes meaning or goes away), licence, the atlas's citation, the URL of `atlas.json`, the atlases (bases with the
  default first, levels, index names, their file) and counts. Then the cells, one per line.
- **Cell**: `atlas`, `id` (as in `#cell=`), the group in TeX, indices and coordinates, `url` (default base and level;
  `?base=…&level=…` before the `#` for others); `values`, every candidate as its source states it (bases, TeX and plain
  value, localization, status, verification, origin item, `via`, for a transport `root` and `chain`, hypotheses,
  techniques, `sources` with locators: a table cell's own, else its item's, then root's and via's); `shown`, per level
  and base what the grid shows (`with_others`: display form, `localization` of the shown value, `requires`, `read`,
  `printed`, the others best first). A cell without a value is left out.
- **Page** `/data/` (`web/content/data.md`): the files with counts and sizes, what a cell holds, a Python example,
  versions, citing; the buttons of the About pages link it (§13.32), About names it, and the home page's schema.org Dataset lists
  `cells.json` as a second distribution. The grid modules under `/assets/data/` stay internal.
- **Each page's raw data** (Konrad, 2026-12-07: "Download raw data [JSON]" and "Download PDF" on each page;
  `scripts/export_pages.py`): `/data/<page path>.json`. A sphere's page: a cells file of that sphere (the spheres'
  files split the atlas's). An item's page (entry, family, table, rule): the item as in `atlas.json`, the cells with
  values resting on it (from it, first carried from it, or carried by a rule from it), each with those values only and
  their `index` among the cell's values. A technique's page: the technique and the items using it. The list pages
  (`/maps/`, `/open/` with the open cells, `/refs/`, `/notes/`, `/dissent/`, `/techniques/`, `/tools/others/`, `/tables/`):
  their list. Each with the build's head, `page`, `kind`, and `references` (every work it cites, in full); schema
  `schema/page.schema.json`. An atlas's page and `/` link the atlas's cells file, `/data/` all cells, `/lean/`
  `/lean/targets.json`; the text pages (About, News, Conventions, Impressum, Privacy, Contribute, Submissions)
  have no JSON. 410 files, 70 MB in all (gzipped a small fraction).
- **Download buttons** (`downloads()` in `web/site/frame.mjs`, at the end of every page's `main`): "Download raw data
  [JSON]" (`download="atlas-of-spheres-….json"`) and "Download PDF", which opens the print dialog (`assets/download.js`;
  hidden without JavaScript): the PDF is the page in its print layout, always the page as built, no PDF files on the
  server (Konrad chose this over prebuilt PDFs). Print layout (`@media print`): no header, console, drawer, buttons or
  "Add information"; the grid's cells print as text, and a grid wider than the paper is scaled to 680 CSS px on
  `beforeprint` (vector, so a PDF reader can zoom in); a print-only line names the site, the page's address, release,
  commit and licence. The same JSON file is in the page's head, `<link rel="alternate" type="application/json">`, so a
  program or agent that reads the HTML finds it without guessing (Konrad, 2026-12-07).
- **No MCP server, no agent write path** (Konrad, 2026-12-07): reading is served by the static files (programs load and
  filter them; a chat agent fetches a page's file), writing goes through the contribution form and its moderation.
- **Checks**: `tests/test_export_cells.py` (files, schema, split, sources, the real values π₃ˢ = ℤ/24,
  π₆(S³) = ℤ/12, π₆,₄(S³,²) over ℂ and its 3-primary part); `tests/test_export_pages.py` (a file per page with data,
  both schemas, the spheres split the atlas, an item's own values only); Playwright "citing" reads `/data/cells.json`, a
  per-atlas file and an item page's file, presses "Download PDF", and checks the print layout.

### 13.27 Results resting on unaudited machine proofs (Konrad, 2026-12-07; first case: the 2026 resolution release)

On 6 December 2026 an unsigned Lean 4 project of about 4.5 million lines was released on Bhargav Bhatt's IAS pages. It
claims resolution of singularities and semistable reduction in positive and mixed characteristic. Its expositions are
reported to be machine-written, the sender to be anonymous, and no human-written preprint exists. Konrad: anything
that rests on these claims stays conditional and unverified until human-written preprints and an audit of the Lean
definitions and axioms exist. His note called this "status: conditional-2026-lean-release". The schema gets no new
status for it. The mapping onto what exists:

- **Reference** `ResolutionLean2026` (the overview, `type: misc`, author `Anonymous`). Its note says what was read, the
  file's hash, and what is known only second hand (authorship, LLM exposition).
- **Machine effort** `resolution_lean_2026` (§13.17), `status: announced` and `unconfirmed: true`. It holds the claimed
  statements, the Lean names, the toolchain and Mathlib pins, and Konrad's rule.
- **Note** `beyond_char_p_inverted_and_resolution_2026` (kind `beyond`, `unverified`). It sits on the
  characteristic-$p$ cells that hold for $\mathbb{1}[1/p]$ and says why they invert $p$ (Röndigs–Spitzweck–Østvær's
  compatible pairs; Hopkins–Morel–Hoyois). It notes that Bachmann–Hopkins remove the Hopkins–Morel part without
  resolution, and that no value rests on the release.
- **A value resting on it** (none today) enters with `status: conditional`, `conditional_on: [resolution_lean_2026]`
  and `verification.level: unverified`. It cites `ResolutionLean2026` at the Lean theorem name it uses, and every source
  that derives the value from it. It never replaces a value that holds today (the resolver prefers proved over
  conditional, §2.2.1). Built 2026-12-07 (Konrad): `conditional_on` takes entry ids and effort ids (E017). An item
  conditional on an effort that is neither `in_mathlib` nor `project_complete` must be `unverified` (**E093**). The
  item's page links the effort's row ("conditional on …"), and that row on `/lean/` (or `/tools/others/`) lists the items
  under "Conditional on it".
- **Lifting the condition**: the preprints and an audit move the effort to `project_complete`. The values that rest on
  it then follow the usual path to `citation_checked`, reading the preprints at their locators.

### 13.28 The grid as a map: zoom and pan (Konrad, 2026-12-06 and 2026-12-07; implemented 2026-12-07)

The grid was a table in a scroll box beside the filters: on a desktop window about five columns and ten rows at once
of the 45 × 36 of the classical unstable atlas, moved only by two scrollbars, with no overview. Now it is a map, after
the map of assess (`web/karte.js` there), in `web/assets/gridmap.js`:

- **One world, moved by a transform.** The table stays a table (screen readers, links, printing, the tests); the box
  around it (`.gridwrap.map`) hides its overflow and moves it by `translate(…) scale(…)`. The box is as high as the
  grid, at most three quarters of the window, so the page around it stays reachable.
- **Input.** Drag moves (a drag opens no cell); pinch, Ctrl + wheel and the pinch of a trackpad zoom about the pointer;
  the plain wheel moves the grid as a scroll box would and lets the page scroll on at the grid's edge (no scroll
  trap); double-click on an empty spot zooms in; buttons "+", "−", "Whole grid", "Start". With the box focused:
  arrow keys, + and −, 0 for the whole grid. A line under the box says so.
- **Rulers.** The column numbers along the top and the row numbers down the left side stay in view at every zoom and
  position; zoomed out they thin to every n-th label; the selected row and column are marked in them.
- **Zoomed out** (below half size) the cells are marks coloured by status (proved in Lean, proved, announced, conditional,
  conjecture, open; vanishing rules grey; hatched empty), so the shape of an atlas shows: the stable range, the
  zeros, the open cells. Since 2026-12-23 a group known only in part (one prime, or a summand missing) is striped, not coloured like a
  whole one, and a key under the map names the marks it has. The buttons stand under the map; inside it they covered cells.
- **Where it starts.** Zoom 1 at the bottom left, the smallest spheres and stems (rows run top-down from the
  largest). A linked cell (`#cell=`, `#sel=`) and a cell opened by click come into view left of the drawer, which
  lies over the map's right part; a cell wider than that room starts right of the row numbers. A cell reached with
  Tab comes into view; a scroll of the box by the browser becomes a move of the map.
- **Without JavaScript** the box scrolls as before, with the static table of the default view (§13.23). Printing
  shows the whole table, untransformed, scaled to the paper (`download.js`).
- **Not done yet**: drawing only the cells in view (the largest grid, 2,625 cells, moves smoothly without it), the
  current view in the address, and the plain table on its own page `/<atlas>/table/` (TODO).
- **Checks**: `web/test/gridmap.test.mjs` (the arithmetic: limits, zoom about a point, fitting, thinning rulers);
  Playwright "the grid is a map" (start, rulers, drag, whole grid, Ctrl + wheel, keys, a linked cell beside the
  drawer) and the phone-width test.

### 13.29 Completion at η, and base rules (Konrad, 2026-12-11; implemented the same day)

Konrad, after the reading of Bachmann–Burklund–Xu: "I decide we need an η-completion level. The base rule is also
sensible." Bachmann–Burklund–Xu compute the stems of the sphere completed at $\ell$ and $\eta$ over every field of
characteristic $\neq\ell$ with all $\ell$-power roots of unity; over algebraically closed fields these are the stems of
$\mathbb{C}$. The atlas could say neither: it had no localization for the completion at $\eta$ (§13.11 left it for
later) and no way to carry a value from one base of an atlas to another.

- **Field** `localization: {kind: completion, at: ℓ, eta: true}`: the groups of the sphere completed at $\ell$ and
  $\eta$, $\pi_{s,w}(\mathbb{1}^\wedge_{\ell,\eta})$. Kind completion only (schema), motivic atlases only (**E038**:
  $\eta$ is a motivic class). Without `eta` a completion is the $\ell$-completion, as before; there is no `eta: false`.
- **Not the ℓ-completion.** The two are different localizations everywhere in the model (`same_localization`,
  `coefficients.loc_key`): never compared (W068, E060 and E062 skip them as they skip any two localizations), the atlas
  never computes the completion at $\eta$ of an integral group (`localize_nf` returns nothing), an integral vanishing
  rule says nothing about a $(\ell,\eta)$-complete value (E061 and E094 skip it: that $0$ completes to $0$ at $\eta$ is not
  assumed), exponent rules are not checked against it (E069), and it is not a value of the $\wedge_p$ view. It ranks
  below every $\ell$-complete value of its cell (`loc_rank`: integral, localized, completed at $\eta$).
- **Where they are one.** Hu–Kriz–Ormsby (2011, Theorem 1): in characteristic $0$ the $H\mathbb{F}_2$-nilpotent
  completion is the completion at $2$ and $\eta$, and it is the 2-completion when $\operatorname{cd}_2(k[i])<\infty$;
  Wilson–Østvær's Proposition 5.10 (arXiv 1601.06398v2, p. 14) says the same for the $\ell$-completion over any field
  of characteristic $\neq\ell$ with that cohomological dimension finite. The data says on which bases: the requirement
  `hko_eta_2`, satisfied by the property `hko_2` of $\mathbb{C}$, $\mathbb{R}$, number fields and $p$-adic fields
  (Hu–Kriz–Ormsby, Proposition 2 and Comment 1). The model uses it in one place only: a base rule at the
  $(2,\eta)$-complete level reads the 2-complete values of a source base that meets `hko_eta_2` as $(2,\eta)$-complete
  ones (`Atlas.eta_is_plain`, `HKO_REQUIREMENT`; `hko_eta_odd` for odd $\ell$, not in the data yet). Elsewhere a value
  completed at $\eta$ on such a base draws **W039** (write the $\ell$-completion there), so on those bases the atlas
  holds only $\ell$-complete values and the identification is never silent.
- **Base rules.** A rule of kind `base_change`: `from_base` (a base of its atlas), `base` (the target, with its
  `requires`), `localization` (a completion, required), an optional `where` (every cell without one), level `sections`.
  At each cell of its region it reads the best value of the source base (`ranked`; a sheaf value only where its
  evaluation there is concrete) that can be brought to its localization: one at that localization; an integral
  concrete value, completed (`localize_nf`; never at $\eta$); and, at the $(\ell,\eta)$-level on a source base meeting
  `hko_eta_2`, an $\ell$-complete value or an integral one completed at $\ell$. The value goes to every base of `base`
  other than the source base that holds no value at that localization yet and does not hold the value read already:
  origin `transport`, the rule as `origin_id` and `via`, the item it was read from as `root`, status and verification the
  weaker of the value's and the rule's, the rule's localization, and the rule's `requires` as hypotheses (kept if the
  value is carried on along a map). Base rules run in the transport passes, so a value they carry can travel on, and the
  cycle guard applies. Groups only: a homotopy sheaf over one base is not one over another.
- **Validator.** **E095**: `from_base` on a rule of another kind or missing, a localization that is not a completion,
  a level other than sections, or a base carried to itself (E010 and E024 for the source base as for any base).
  **W065** also where a target base has a value of its own at the rule's localization that differs from the one the rule
  reads; **W052** for a base rule with no cell in the window.
- **Display.** The mark ∧₂,η ("(2,η)-complete value: a group of the sphere completed at 2 and η, not the integral group
  and not in general the 2-complete one") in the cell, the legend, screen-reader labels and the drawer; "(2,η)-complete"
  in item titles and the stem pages. A carried value shows ↔ as a value carried along a map does; the drawer names the
  base rule ("carried over from another atlas or base") and its hypotheses. A base rule's page says what it carries from
  where, to which base, and lists the first cells it filled with links into the explorer on the target base.
- **Lean, export.** A base rule and an item completed at $\eta$ have no statement (skip category `localized`). The cells
  export repeats `eta: true` in a value's localization (`schema/cells.schema.json`); `origin.id`, `via` and `chain` name
  base rules as they name map rules.
- **Data (2026-12-11).** `bbx_alg_closed_char0_from_c` ($\mathbb{C}\to$ algebraically closed fields of characteristic
  $0$, 2-complete; Bachmann–Burklund–Xu, Theorem 8.3, with Hu–Kriz–Ormsby, and the proof of Wilson–Østvær's Lemma 6.4),
  `bbx_alg_closed_eta_from_c` ($\mathbb{C}\to$ algebraically closed fields of characteristic $\neq2$, $(2,\eta)$-complete)
  and `wo_alg_closed_char_p_from_c` ($\mathbb{C}\to$ algebraically closed fields of characteristic $p>2$, 2-complete for
  $s\geq w\geq0$; Wilson–Østvær, Theorem 6.6). They replace the vanishing rule `bbx_alg_closed_negative_stems`. No odd
  prime: the atlas holds no $\ell$-complete values over $\mathbb{C}$ for odd $\ell$ that are not already stated over
  every perfect field.

### 13.30 The signs of the atlases: rails and board (Konrad, 2026-12-16; implemented the same day)

Konrad: "I like the LCARS inspiration, and I think we can take it a tiny bit further to have more of a visual identity in
the atlas", with "some way of indicating stable vs unstable" and "another way for motivic->c2->classical". From the
directions drawn the same day Konrad chose "Rails + board". `web/lib/signs.mjs` draws all of it; the key for readers is on
`/conventions/#the-signs-of-the-atlases`.

- **The sign.** Two facts, each a shape, so that neither needs a colour. *Theory*: one bar per theory that the maps lead on
  to, motivic three, $C_2$ two, classical one; étale has dots, and the maps to it add no bar. *Kind*: unbroken bars for
  stable, bars in pieces for unstable; η-periodic is stable with one gap. The colours `--t-motivic`, `--t-c2`,
  `--t-classical`, `--t-etale` (light and dark, contrast at least 5.7:1 on page and panel) are used for the bars only:
  text, borders and fills of an atlas take the site's colours, so an atlas never looks like a status. On the button of the
  atlas shown the bars take the colour of the letters.
- **Where.** Beside the atlas's name wherever an atlas is named as a place to go (breadcrumbs, lists, tables, cards, subnavigation,
  drawer, concept map), `aria-hidden`, since the name says the same. Each drawing is in a page once and only if used.
- **The rails.** On the explorer pages the same bars run over and beside the heading and the console, with the atlas's name
  on them. CSS borders and a mask, no script; on paper they print with
  their cuts.
- **The board.** The console's atlas buttons stand where the maps put them: theories from left to right, unstable over
  stable, η inverted left of motivic stable. The arrows are the recorded maps between neighbours (`vocabularies.maps`),
  named in the upper row; maps past a neighbour (motivic to classical, to étale) are on `/maps/` only. The words go below
  74rem and while the drawer is open: the board then ends at the drawer, so that every atlas can still be reached with the
  open cell. Below 46rem the board turns, theories downwards. The buttons are in the page row by row, so the
  keyboard goes through them as they look. An atlas without a place in `PLACE` comes after the others.
- **Buttons.** The plates of the atlases and the console's other buttons share one rounding, `--btn-radius` (Konrad, 2026-12-16).
- **Light and dark.** The site follows the system; the button in the header switches to the other one (Konrad, 2026-12-16):
  `assets/theme.js`, in the head before the stylesheet, sets `data-theme` on the root. The choice is in local storage only while it
  differs from the system's. Paper is always light.
- The logo keeps its own colours.

### 13.31 Long lists folded, the sections beside them (Konrad, 2026-12-16; implemented the same day)

Konrad: "Our pages are also too long, we need to find a better way of structuring it"; to the proposal to fold them: "Yes,
fold them". First on `/dissent/`, `/refs/`, `/notes/` and `/maps/`; `/lean/`, `/open/`, the open cells by atlas and the sphere
pages are still long.

- **A line per item** (`foldRow` in `web/site/frame.mjs`): a `<details class="row">` whose summary is the item's heading, with one fact
  beside it (the sources, the year, "cited by 8", the property). No link stands in a summary, since it would navigate
  instead of opening. All of the text is in the page, so search engines and readers without JavaScript have it.
- **Addresses stay.** The item's id sits on the hidden part, not on the summary: a link to it then opens the line in Chromium,
  Firefox and WebKit, without JavaScript too.
- **"Open all"** above each list, for reading through and for searching in the page where a browser does not look into
  closed lines. On paper every line is open (`download.js`; without JavaScript by `::details-content`, seen in Chromium only).
- **The sections beside the page** (`sided`): from 64rem the subnavigation (§13.22) stands left of the text, stays in view and
  marks the section one is in; narrower it is the row of buttons above the page, as before. `/refs/` has no sections and
  keeps its full width and its three orders.
  Since 2026-12-23 (Konrad: "such a sidebar menu works better than a subheading menu sometimes", the atlases excepted) also on `/open/`, `/open/groups/`, `/lean/`, `/lean/definitions/`,
  `/lean/elsewhere/`, `/tables/`, `/tools/others/`, `/techniques/`, `/about/` and `/conventions/`. The side has the page's own sections; links to other pages, and the atlas buttons of
  `/open/`, stay in the row on top. Without a list of its own a sided page gets one from its `<h2>` (`sectionNav` in `web/site/frame.mjs`).
  The same day (Konrad, on `/ext/motivic-c/`) also on all pages under `/ext/`, `/tools/`, `/tools/speed/`, `/open/solved/`, `/progress/`, `/data/`, `/news/` and the essays under
  `/notes/`. On the Ext pages the side also has small buttons for the parts of the chart and for some stems of the long table (`stems` in `page()`); the stem in view is
  marked besides its section. Below 64rem these are left out. The atlases, their entries, tables and stem pages stay without a list.
- `/maps/` lists its map rules by map, no longer in one table. Since 2026-12-23 `/notes/` and `/maps/` have a page per item instead of folds (§13.50); on `/maps/`
  only the exact sequences fold.

### 13.32 The LCARS frame of the site (Konrad, 2026-12-16; implemented the same day)

Konrad chose four steps from a mock-up, strong enough to be the site's own look and quiet enough for a reader who never saw
Star Trek: no capitals beyond the small labels, no display font, no black ground in light mode.

- **Top.** The site's name on an elbow in the brand colour that turns into a bar; the bar ends in the colours of the three
  theories with a realization chain (decoration only). The menu stands above the bar, under 79rem below it; the current entry is
  a filled button.
- **Menu and groups.** Eleven entries. *Techniques* stands under Notes (Konrad, 2026-12-23; its addresses stay); *Source tables* stand under References; *Other tools* under Tools (2026-12-22); *Conventions*, *Data* and *What's new* under About;
  *Submissions* under Contribute (with the write path on). Each page of a group begins with a row of buttons
  naming its sisters, the current one filled (`GROUPS` in `web/site/frame.mjs`), and the menu marks the group's entry.
- **Foot.** The elbow turned over: version (to What's new), commit, licences, Impressum, Privacy, nothing else.
  "All data" stands beside "Download raw data [JSON]".
- **Panels.** On an item's page its key statement (`p.answer`) and its table of facts stand on a tinted ground with a rounded
  edge in the colour of the atlas's theory (`data-theory` on `body`, `--edge`). Only these two.
- **Section headings** (`main > h2`): a cap in the same colour and a thin line to the right end.
- On paper none of this is drawn.

### 13.33 Exact sequences (2026-12-17)

A map rule speaks about one map. A fibration says more: three maps in a row are exact.

```yaml
sequences:
- id: james_ehp_2
  params: [n, i]
  where: n >= 1 and i >= 1
  terms:                      # three groups that follow one another; `map` leaves the group
  - {atlas: classical_unstable, target: {n: n}, source: {i: i}, map: E}
  - {atlas: classical_unstable, target: {n: n + 1}, source: {i: i + 1}, map: H}
  - {atlas: classical_unstable, target: {n: 2*n + 1}, source: {i: i + 1}, map: P}
  shift: {i: -1}              # after the third group the first one again, with i - 1
  localization: {kind: completion, at: 2}   # optional
```

- **Meaning.** Where `where` holds, the sequence is exact at the second group, at the third, and at the first one of the next
  round. The groups may lie in different atlases over the same bases. With a `localization` all values are brought to it first.
- **Forced values** (`scripts/atlas/sequences.py`). Both neighbours 0: the group is 0. A map $A\to B$ with a 0 before $A$ and a 0
  after $B$, exact at both: an isomorphism, which carries a value into an empty cell, with origin `transport` and the sequence as
  `via`. Status and verification are the weakest of the value's, the zeros' and the sequence's. The maps between the atlases go
  first: a sequence adds only what they leave open. Outside the window a group is known only if a vanishing rule says 0.
- **Bounds** for a cell without a value, shown in its drawer ("By exactness"): a quotient of, a subgroup of, the order divides, the rank is
  at most; and the order itself where the other groups of a run between two zeros are known and finite.
- **Not derived:** extensions.
- **Checks.** **E096**: three neighbouring groups that no exact sequence has (rank, order, exponent, number of generators at
  each prime), or a run between two zeros whose ranks or orders do not cancel. These are necessary conditions only. **E097**: the three groups
  over different bases, or a shift of an unknown parameter.
- **Shown** on `/maps/#sequences`. No Lean statement yet.
- **Data.** James's EHP sequence, integrally for odd $n$ and completed at 2 for every $n$.

### 13.34 The groups acting on spheres (2026-12-17)

The homotopy groups of $\operatorname{SU}(n)$, $\operatorname{SO}(n)$ and $\operatorname{Sp}(n)$ are three atlases beside those of the
spheres, under a heading of their own, "Groups acting on spheres": each group acts transitively on a sphere, and the fibration
$G(n-1)\to G(n)\to S^{dn-1}$ ($d=1,2,4$ for $\operatorname{SO}$, $\operatorname{SU}$, $\operatorname{Sp}$) ties its homotopy to theirs. The
atlas stays an atlas of spheres: the title of the site and its counts of "atlases of spheres" do not include them.

- **Kinds** `classical_su`, `classical_so`, `classical_sp`, from one function in `scripts/atlas/kinds.py`: target $n$ (the size of the
  matrices), source $i$, the group at the identity. One grid, $n$ against $i$; the window is $i\le36$ for $\operatorname{SU}$ and $\operatorname{Sp}$ with $n\le12$, $6$ (for $\operatorname{SU}(3)$, $\operatorname{SU}(4)$, $\operatorname{Sp}(2)$ the tables of Mimura–Toda (1964) end at degree 23, Furukawa (1978) integrally to 27, Oda (1978) at 2 to 36),
  as far as the tables of Mimura (1967) go; for $\operatorname{SO}$ it is $i\le29$ with $n\le27$ (2026-12-17: Yang et al. have
  the groups in degrees 23 to 29; degrees 24 and 25 integrally, 26 to 29 at 2, degree 29 only for $n\le6$ and $n\ge15$; $\pi_{28}(\operatorname{SO}(11))$ is open in the source).
- **Stable range.** $\pi_i(G(n))$ is Bott's group for $i<d(n+1)-2$. Two families and a vanishing rule per group.
- **Maps.** `evaluation` $A\mapsto Ae$ to the sphere $S^{dn-1}$, same $i$; `j_homomorphism` from $\pi_i(\operatorname{SO}(n))$ to
  $\pi_{i+n}(S^n)$; `covering` for $\operatorname{Sp}(1)\to\operatorname{SO}(3)$, $\operatorname{Sp}(2)\to\operatorname{SO}(5)$ and
  $\operatorname{SU}(4)\to\operatorname{SO}(6)$. A map kind may be defined for some cells only: the coverings exist for these $n$.
- **Sequences** (§13.33): the fibrations above, one per family of groups.
- **Direct sums across atlases.** A summand of a rule of kind `direct_sum` may name its `atlas`; without it, it is the rule's own. So
  $\pi_i(\operatorname{SO}(8))$ is the sum of a cell of $\operatorname{SO}(7)$ and a cell of $S^7$. E023 for an unknown atlas.
- **J.** Two map rules from Adams (1966), in the stable range $n\ge i+2$: one-to-one for $i\equiv0,1\pmod8$, onto for $i=1,3,7,11$. In the other
  degrees $i=4s-1$ the image is the summand of `adams_image_of_j_summand`.
- **Values completed at 2.** Part of the literature gives 2-primary components only; they are entered with
  `localization: {kind: completion, at: 2}` (§13.11), never as integral groups.
- **Beyond the stable range.** $\pi_{2n}$ to $\pi_{2n+3}$ of $\operatorname{SU}(n)$ and $\pi_{4n+2}$ of $\operatorname{Sp}(n)$ are families in $n$;
  their orders are `factorial` and `gcd24` (§2.3). Kervaire's groups $\pi_{n+r}(\operatorname{SO}(n))$, periodic in $n$ modulo 8, are written out as
  cells of the window. Where two sources have a cell, the earlier table has it and cites the later one as confirmation.
- **Lean.** `lean/AtlasOfSpheres/Theory/Groups/ClassicalGroups.lean`: the groups are mathlib's matrix groups with the topology of matrices.
  The evaluation maps are defined in `ClassicalGroupsEval.lean`; `ClassicalGroupsValues.lean` proves first values: the splittings of
  $\operatorname{SO}(2)$, $\operatorname{SO}(4)$, $\operatorname{SO}(8)$, $\operatorname{SU}(2)=\operatorname{Sp}(1)=S^3$, $\pi_3(\operatorname{SU}(n))$ for
  $n\ge2$. `JHomomorphism.lean` defines J: a rotation acts on $S^n=\mathbb{R}^n\cup\{\infty\}$, hence on the collapse $q\colon I^n\to S^n$; the loop
  $A\mapsto(Aq)\cdot q^{-1}$ in $\Omega^nS^n$ is moved to the constant base point. The stable families need Bott periodicity, which neither mathlib nor TauCeti has.
- **Site.** The console has a row "Groups" under the board; the sign is a row of rings (§13.30); on the concept map they stand above.

Since 2026-12-25 the rules go to $\pi_{2n+6}(\operatorname{SU}(n))$ and $\pi_{4n+8}(\operatorname{Sp}(n))$ for every $n$, after Mimura's survey (Handbook of Algebraic Topology, 1995, p. 971), which states them without proof.

### 13.35 Progress against a goal (Konrad, 2026-12-17)

`/progress/`, a page under About, says how far each atlas is. Konrad chose the picture and the goal of 128 stems; the other goals are
proposals he agreed to the same day.

- **Goals.** One finite window per atlas, larger than the one in the grids (`GOALS` in `scripts/atlas/progress.py`, with the reason for each):
  stems 0–128 for the classical stable and the $\eta$-periodic atlas, 0–64 for the classical unstable and the étale one, $0\le w\le s\le32$ for
  the motivic and the $C_2$-stable one, small spheres with stems 0–8 for the two unstable bigraded ones, degrees to 32 for the groups. The
  atlas is expanded to the goals a second time during the build; `display` in the data does not change.
- **What counts.** Each group once, by the best thing known: proved in Lean; wholly known (the integral group, proved in the literature, over
  every perfect field); partly known (some primes, some fields, a hypothesis, an unknown piece, announced); a trace (a bound); open. A value at 2 is
  never the whole group, and a rational value alone is open (§13.20). Left out: groups that are 0 for reasons of dimension, spheres of
  dimension 1, $\operatorname{SO}(2)$, and all but one of the copies of a stable group.
- **Picture.** A bar per atlas, its length the goal, a column per stem filled by the share of its groups in each class; under it a line as far as
  there is no gap; on demand every group as a square in the same columns. Drawn as SVG at build time, so it needs no JavaScript;
  `progress.js` adds what stands under the pointer. The bar of the stable stems is also on the home page.
- **Over time** only the number of statements proved in Lean, on `/news/` and `/progress/`. Its days are in `web/content/lean-history.json`,
  because the server builds without the whole git history; `scripts/lean_history.py` adds a line, and a test fails when the last one is stale.
- **Data.** `/data/progress.json` has every cell of every goal as a letter (schema `page.schema.json`, kind `progress`).

### 13.36 The stable groups: the row $n=\infty$ (2026-12-17)

The atlases of §13.34 have one row more, the stable groups $\operatorname{SU}$, $\operatorname{SO}$, $\operatorname{Sp}$ (the unions over $n$). They are
rows of the same atlases, not atlases of their own: one look shows where a column becomes constant.

- **Index.** The size $n=\infty$ is the integer `INFTY` ($10^6$) in `scripts/atlas/kinds.py`, above every window. So the regions of families and
  vanishing rules, such as $i<n-1$, hold there without a case of their own, and Bott's items give the whole row. An item whose region contains
  large $n$ must be true for the stable group too. Outside Python the index is the string `"inf"`: in the bundle, in `/data/` and in
  addresses (`/so/#cell=inf_3`).
- **Maps.** `stabilization` from $G(n)$ to the row $\infty$ of the same atlas, with the isomorphism for $i<d(n+1)-2$ and the edge
  $i=d(n+1)-2$, where it is onto; `stable_j_homomorphism` from $\pi_i(\operatorname{SO})$ to $\pi^s_i$, the only map defined on the row $\infty$.
  The drawer lists maps within the atlas under "In this atlas"; the concept map leaves them out.
- **Lean.** The stable groups are the colimits of $\pi_i(G(n))$ along the block embeddings (`ClassicalStableGroups.lean`, in the category of
  groups, as for `StableStem`; that this is $\pi_i$ of the union is the usual compactness argument, not proved). The six rules of the stable range
  of `stabilization` are statements and proved in Lean; the two rules of `stable_j_homomorphism` have none yet. The Lean statements of Bott's items
  are about finite $n$.

### 13.37 The exceptional groups (2026-12-17)

One small atlas, `exceptional`, with a row for each compact, simply connected exceptional group; it starts with $G_2$ and $F_4$ (Konrad,
2026-12-17); $E_6$, $E_7$, $E_8$ follow at the prime 2 from Kachi (1968): $i\le22$, $25$, $28$, with $E_7$ in degree 23 left empty (a misprint, erratum `kachi_1968_e7_degree_23`). Only $G_2$ acts transitively on a sphere, $S^6$; $F_4$ is here because $\operatorname{Spin}(9)\to F_4$ ties it to
$\operatorname{SO}(9)$.

- **Index.** The target is the rank $n$: $2$ for $G_2$, $4$ for $F_4$, and $6,7,8$ kept for $E_6,E_7,E_8$. A rank without a group in the atlas
  is no cell. The grid's rows are numbered without gaps (`group`) and headed by name: a kind may give `row_names`, which the bundle and the
  explorer pass on.
- **Maps.** `evaluation` $G_2\to S^6$; `inclusion` (a new map kind) for $\operatorname{SU}(3)\to G_2$, $G_2\to\operatorname{Spin}(7)$ and
  $\operatorname{Spin}(9)\to F_4$, the last two read on $\operatorname{SO}$, which has the same groups for $i\geq2$. Each is defined for one $n$.
- **Sequences** (§13.33): $\operatorname{SU}(3)\to G_2\to S^6$ and $G_2\to\operatorname{Spin}(7)\to S^7$. The fibration over
  $F_4/\operatorname{Spin}(9)$, the octonionic projective plane, is not entered: the plane has no atlas.
- **Values.** Mimura (1967) to degree 22 for $G_2$ and 21 for $F_4$; degree 23 settles his two open extensions, for $G_2$ by
  Miyauchi–Mukai–Ohara, for $F_4$ by an argument of the atlas's own, written out in `f4_degree_23`. $\pi_{22}(F_4)$ is $\mathbb{Z}/9$ or
  $\mathbb{Z}/27$ and has only its 2-primary value.
- **Lean** (2026-12-18). $G_2$ is the group of automorphisms of the real octonions, $F_4$ that of the compact Albert algebra
  $H_3(\mathbb{O})$, each with the topology of the linear automorphisms of a finite-dimensional real vector space
  (`ExceptionalGroups.lean`, on TauCeti's octonions and Albert algebra); a cell is `Additive (G2Pi i)` or `Additive (F4Pi i)`, and
  a cell completed at a prime is tensored with `ℤ_[p]` as for the classical groups (§5.7: the groups of a compact Lie group are
  finitely generated). $E_6$ is the group of $\mathbb{C}$-linear automorphisms of the complex Albert algebra
  $H_3(\mathbb{O})\otimes\mathbb{C}$ that preserve the determinant (a cubic form) and the Hermitian form $\langle X,Y\rangle=T(\tau X\circ Y)$,
  $\tau$ the complex conjugation of the coefficients (Yokota, *Exceptional Lie groups*, arXiv:0902.0431, §3.1 and Theorem 3.9.2), with the topology of the units of the
  endomorphisms in their module topology; a cell is `Additive (E6Pi i)`. That these, and $E_7$ below, are the compact, simply connected groups of
  their type is classical and not proved in Lean; checked for $E_6$: the Hermitian form is a sum of squares of absolute values, the
  cube roots of unity are in the group, $-1$ is not. $E_7$ is the group of $\mathbb{C}$-linear automorphisms $\alpha$ of Freudenthal's space
  $\mathfrak{P}=\mathfrak{J}\oplus\mathfrak{J}\oplus\mathbb{C}\oplus\mathbb{C}$ with $\alpha(P\times Q)\alpha^{-1}=\alpha P\times\alpha Q$ that preserve
  its Hermitian form (Yokota §§4.1, 4.2 and Theorem 4.9.2; the formulas of $P\times Q$ are transcribed, and checked in Lean on the scalar
  matrices against his Lemma 4.1.1); a cell is `Additive (E7Pi i)`. $E_8$ is the group of $\mathbb{C}$-linear automorphisms of the Lie algebra
  $\mathfrak{e}_8^{\mathbb{C}}=\mathfrak{e}_7^{\mathbb{C}}\oplus\mathfrak{P}\oplus\mathfrak{P}\oplus\mathbb{C}^3$ that preserve its Hermitian form
  (Yokota, Theorem 5.1.1, §5.5 and Theorem 5.5.5), with $\mathfrak{e}_7^{\mathbb{C}}$ the Lie algebra of endomorphisms of $\mathfrak{P}$ generated by the
  $P\times Q$; a cell is `Additive (E8Pi i)`. The Jacobi identity and the invariance of the Hermitian form are not proved in Lean: they are
  checked numerically on random elements by `lean/numerics/yokota_check.py`, with Lemma 4.1.1 for $E_7$. $\pi_1$ of a topological group at $1$ is a commutative group in Lean (`TopologicalGroupPi.lean`, by the Eckmann–Hilton argument
  with the pointwise product of loops), so $\pi_1(E_6)$, $\pi_1(E_7)$ and $\pi_1(E_8)$ at 2 are tensor products like the other cells.
  The maps to and from the exceptional groups have no Lean rendering yet.
- **Site.** The fourth button of the row "Groups"; on the concept map between $\operatorname{SU}(n)$ and $\operatorname{SO}(n)$. The table pages
  of all atlases of Lie groups have the group as row and the degree $i$ as column, instead of the stem $i-n$, which means nothing there.


### 13.38 The steps of a computation (Konrad, 2026-12-21; `research/ext-pages-plan.md`)

Decided with K5 of `research/elements-spectra-ext-plan.md`: D1–D4 and D6–D8 of the Ext plan as proposed there; D5 (ℝ before
BP\_\*BP) is open. Built: the tables (P1), the pages (P2) and the bound (P3) on 2026-12-22, and Ext in Lean, classical and over ℂ, both for
$t\le30$ since 2026-12-23 (P4, P5). Not built: differentials of the sphere, extensions, other bases.

- **Layers.** Ext table → differentials → E∞ → extensions → group. The first three are no atlases of homotopy groups: they have pages of
  their own under the heading "How the groups are computed" and are not counted among the atlases.
- **Ext table.** One item per table: base, prime, range, program, sources, verification. Its classes are in a generated file in `data/ext/`,
  each with degree $(s, f, w)$, the power of τ that kills it, name, and products. Outside the range nothing is claimed. Ext over the
  sub-Hopf algebras $A(1)$ and $A(2)$, classical and over ℂ, are tables of the same kind: the $E_2$ pages of ko, tmf and their motivic
  forms (§13.40).
- **Maps.** τ = 1 from ℂ to classical; the copy of the classical table in $s+f=2w$; later ρ inverted from ℝ to classical, and the splitting
  for $C_2$; the restriction from $A$ to $A(1)$ and $A(2)$. The build checks each on the whole common range.
- **Bound.** At the prime 2 the order of a stem is at most 2 to the number of its classes, where the spectral sequence converges (cited). A
  value that is larger is an error (**E103**). The bound is shown on cells without a value. It is used only in the stems a table has
  completely (`complete_to_stem` in the file: 40 classically, 30 over ℂ), which a test compares with longer published tables. Since the
  large table, E103 takes its numbers from there: classically the classes left after d₂, from stem 91 on the bounds below.
- **Bounds from longer differentials** (Konrad, 2026-12-22): `scripts/ext_bounds.py` derives from published tables (d₂, d₃ to stem 90), the
  cofibre of τ by the atlas's program `algnov`, compared with the published table in every run, and the weights of the large table which differentials are forced, and writes `data/ext/stem-bounds-2.json`. They are the atlas's
  conclusion (§13.43) and the pages say so; the argument, its tests and what it depends on are in `research/stem-bounds.md`. Since 2026-12-25 the unit map of tmf lowers them once more; the file has both columns, the site shows the second. They determine no group.
- **The large table** (Konrad, 2026-12-22): Ext over ℂ far beyond 60, computed with the atlas's fork of `sseq` (`cmot`), as
  `data/ext/motivic-c-large.csv.gz` with the counts per stem in `large-2.json`; `scripts/ext_large.py` writes both, and compares every
  bidegree at τ = 1 with the published classical table while it does. The page `/ext/large/` has the download, an overview chart, and the bounds. The program has its own section
  on `/tools/` (`#our-program`, with the reasons for its speed and its measured cost, `data/ext/cmot-timing.json`); the general method is on `/ext/` (`#method`) (Konrad, 2026-12-22). `/tools/#algebraic-novikov` describes `algnov`, the program for the algebraic Novikov spectral sequence, a repository of its own, with its measured cost (`data/ext/algnov-timing.json`). The published d₂ (Zenodo 8021736) enters only as the number of classes it leaves in a stem.
- **Pages.** `/ext/`, `/ext/classical/`, `/ext/motivic-c/`, `/ext/mod-tau/`, `/ext/large/`, and a section on the page of every stem that has a bound. The two charts
  (Konrad, 2026-12-22) are drawn from the large table up to stem 95, in three parts, and link each class to its line below; the text says
  everything the chart shows. Over ℂ an $h_1$-tower of classes killed by τ is an arrow at its first class. The tables to
  $t\le60$ of `scripts/ext_motivic.py` stay as an independent check, for E103 and as downloads.
- **The cofibre of τ** (Konrad, 2026-12-23): `/ext/mod-tau/` shows its Adams spectral sequence over ℂ to stem 95 with every differential, from
  `algnov` and the maps between it and Ext over ℂ. `scripts/mod_tau_tables.py` writes `data/ext/mod-tau-2.json`: in each degree a basis in which
  every differential goes from one class to one class, each class a sum of images $x$ and lifts $\bar x$ of classes over ℂ, and the $h_1$-towers
  after their first class left out. `/ext/mod-tau/2/`, `/eta/` and `/nu/` do the same for the cofibres of 2, η and ν modulo τ
  (`mod-tau-cofibre-*.json`), whose classes are named by the classes of the cofibre of τ on the two cells, $x[0]$ and $x[n]$.
  Each has two pages, stems 0 to 60 and 61 to 95 (`higher/`; Konrad, 2026-12-23): the published names end at 95. Where only $d_r=0$ for $r\le14$ is proved,
  the file (`zero_through`) and the page say so: one class in stem 95 modulo 2, and one in stem 96 of the cofibre of τ.
- **Names.** `scripts/ext_names.py` matches the classes with the published chart data of Isaksen–Wang–Xu: all identifications that respect degree,
  torsion and the products with $h_0,h_1,h_2$. A class gets a name (or a sum of names) if all of them agree on it, up to multiples of τ and classes killed by a
  smaller power of τ (`data/ext/names-c-2.json`); else a product that is exactly that class; else none, and its place stands for it.
- **Differentials and extensions** are items with `status`, `verification` and a locator, like every other item. The page of a stem lists the
  ones it rests on. A hidden extension is a relation (§13.39).
- **Wording.** "Proved in Lean" on an Ext table speaks about Ext, not about homotopy groups; the page says so at the top.
- **Charts.** The rule of 2026-12-08 stays: tables are transcribed, charts are not read. Where a source has charts only, look first for
  the data behind them.

### 13.39 Elements and relations (Konrad, 2026-12-21; `research/elements-spectra-ext-plan.md` §3)

The atlas names the elements of its groups, not only the groups: Toda's $\eta_n$, $\nu'$, $\bar\mu$, Isaksen's names over ℂ. Built
2026-12-21: the format and its checks (`scripts/atlas/checks_elements.py`); first data on 2026-12-23 (§13.52).

- **Element tables** (`element_tables`), like tables (§13.10): one item per source table, one verification, many rows. A row is an
  element: `name` (LaTeX, as in the source), `aliases` (its names in other sources), its cell (`target`, `source`), its `order` (an
  integer, or `infinite`), its Adams `filtration` where the source gives it, and `detected_by` (a class of the Ext table named in `ext`).
  A row may carry its own `citations`. An element table adds no value to a cell; the build checks the cells' values against it.
- **Bases.** Rows marked `basis` are a basis of their cell: the cell is the direct sum of the cyclic groups they generate. Then the orders
  give the value (**E098**), checked against an integral, concrete value over the table's base, or for a table completed at $p$ against the
  $p$-completion of that value.
- **Detecting classes.** In a stable atlas (classical, motivic) an element detected by an Ext class sits in that class's stem, filtration
  and weight (**E099**, also for an Ext table that does not exist).
- **Names.** Per atlas; one name (or alias) names one cell (**E102**). Two sources may list the same element: both rows stay, as for
  disagreeing values the later source is shown.
- **Relations** (`relations`): `kind` `product` (`of` two factors, composition or the product in $\pi_*$), `toda_bracket` (`of` three
  entries; `equals` an element of the bracket, `indeterminacy` in LaTeX) or `hidden_extension` (`of` = (by, from), by an element or `2`);
  `equals` an element or `0`. Each with `status`, `verification` and a locator, like every item. **E100** for a name that no element
  table of the atlas has; **E101** when the degrees do not add up (a bracket lies one stem above the sum; stems in the classical atlases,
  stem and weight in the motivic and $C_2$ stable ones), or a product's filtration is below the sum of its factors'.
- **First data** (W2): the classical stable stems 0–20 (built, §13.52); then the stems to 90
  (Isaksen–Wang–Xu), the elements over ℂ (Isaksen, *Stable stems*) and the unstable stems (Toda).
- **Site** (built: the pages of stems and spheres and the line in the drawer, §13.52, §13.53; the rest not): the drawer of a cell lists its generators with order, filtration and detecting class; a page of elements and a page of
  relations per atlas; both in `/data/` beside the cells.

### 13.40 Spectra (Konrad, 2026-12-21; `research/elements-spectra-ext-plan.md` §4; nothing built)

- **Atlases under a heading "Spectra"**, not counted among the atlases of spheres (as the groups, §13.34): `classical_spectra` with rows
  ko, ku and tmf, and the $K(1)$-local sphere as one row per prime (instead of a page of its own: `research/k1-local-page.md` is
  superseded); `motivic_kgl` and `motivic_kq` over fields, their values symbols of the base ($K$-groups, Grothendieck–Witt and Witt
  groups), concrete over ℂ, ℝ and finite fields.
- **Covers.** The effective covers of KGL are shifts of kgl, so a rule. For KQ the very effective covers come in three kinds up to
  $(8,4)$-periodicity (kq, $\tilde f_1\mathrm{KQ}$, $\Sigma^{4,2}\mathrm{ksp}$; `research/spectra-reading.md` §5); rows or pages is K3, open.
- **Maps.** The unit maps from the sphere, ko → ku, tmf → ko, kq → kgl, realizations, covers; each a map rule with a source.
- **Sources.** tmf from the tables of Bruner–Rognes (2021), not from charts (§13.38).

### 13.41 Primes inverted: the bases `p_geq_5` and `p_geq_11` (Konrad, 2026-12-21; implemented the same day)

Konrad: "a base p_geq_5 like three_primary, so the tables enter as printed". Mimura–Toda (1970) give, for each quasi $p$-regular
prime $p\geq5$ of $F_4$ and $E_6$, the $p$-torsion of the homotopy (one row per prime, "others: 0" below a bound). §13.11 had
completion at one prime, the inverted characteristic and rationalization; nothing held all primes $p\geq5$ at once.

- **Field.** `localization: {kind: inversion, at: [2, 3]}`: the groups tensored with $\mathbb{Z}[1/6]$, which keeps the $p$-primary
  components for $p\geq5$. `at` is a list of distinct primes in increasing order (schema `inverted_primes`; otherwise E034); `at: char`
  keeps its meaning. On a base or an item, as the other localizations; not on a map rule or implication (E081, as for every inversion).
- **Values.** Written as the localized group: a free summand $\mathbb{Z}[1/6]$ is `Z` (as $\mathbb{Z}[1/p]$ with the characteristic
  inverted), the torsion as the sum of the printed rows, $\pi_{26}(E_6)\otimes\mathbb{Z}[1/6]=$ `Z/5 + Z/7 + Z/13`. **E047**: torsion
  of order divisible by an inverted prime; `Z_p` and `Q` are E035 and E036 as before.
- **Bases.** `p_geq_5` (label "primes ≥ 5 together (2 and 3 inverted)", button "p ≥ 5") and, Konrad's "Yes, add p_geq_11" of the same day,
  `p_geq_11` (`at: [2, 3, 5, 7]`, ⊗ ℤ[1/210], button "p ≥ 11"), in the atlas `exceptional`; like `three_primary` not specializations of
  `integral`, so no map evaluates there and no rule carries a value to them. Another set of inverted primes is one more base entry and a
  short button label in `web/site/console.mjs`: the checks, the mark and the Lean reading take the primes from the base.
- **Comparison.** `localize_nf` brings an integral value to it (`terms.invert`: the rank stays, torsion at 2 and 3 vanishes), for W068
  on a shared base. Because a localized base shares no base with `integral`, **W049** compares each value on a localized base
  (`two_primary`, `three_primary`, `p_geq_5`) with the explicit integral values of the same cell, the integral one localized first:
  `Z/720 + Z/6` agrees with `Z/5`. The three bases were silent against the integral ones before; W049 found nothing in the data.
- **Grid.** The mark is `[1/6]` (the product of the inverted primes), with the words "value with 2 and 3 inverted (⊗ ℤ[1/6])" in the
  legend, for screen readers and in the drawer; the coefficients view [1/char] does not count it as its own (`markMatches`), and the wild
  guesses do not rest on it yet. In the data export (`schema/cells.schema.json`) `at` may be such a list; `format_version` stays 1.
- **Lean.** In the atlases of finitely generated groups (`LOCALIZED_KINDS`), the cell tensored with `Localization.Away (N : ℤ)`, $N$ the
  product of the inverted primes (6, 210), the value read in it: `Z` is that ring, `Z/n` for $n$ prime to $N$ is `ZMod n`
  (`ctx.loc = ("inversion", N)`); such a base has no field (`BASE_FIELD` is not needed for it). Elsewhere no statement.
- **Data.** `mimura_toda_1970_p_geq_5`: $F_4$ for $3\leq i\leq33$, $E_6$ for $3\leq i\leq31$, from Tables 3 and 4 and Lemma 4.3 (the
  free part), every row recomputed from the factors of Table 1 before it entered. Tables 5 and 6 ($E_7$, $E_8$) start at $p=11$: those
  groups are not quasi $p$-regular at 5 and 7, so they have no value on `p_geq_5`. They are `mimura_toda_1970_p_geq_11`: $E_7$ for
  $3\leq i\leq41$, $E_8$ for $3\leq i\leq81$ without degree 74 (erratum `mimura_toda_1970_table_6_e8_degree_74`). For them the window of
  the exceptional atlas runs to degree 81 (it ended at 36).

### 13.42 Recent preprints whose proofs were not checked (Konrad, 2026-12-22; implemented the same day)

Du 2026 (arXiv 2612.28733) is a single-author preprint, not refereed, written with the help of ChatGPT, whose author takes
responsibility for the proofs. Konrad: its results keep `status: proved`, and the pages say what was not checked. This differs from
§13.27, where no author stands behind the claims.

- **Field.** `proofs_unchecked: true` on a reference. It says nothing about the statements, which are read at their locators as always.
- **Pages.** An entry, family, table or rule that cites such a work says under its answer "… is a recent preprint; its proofs were not
  checked here"; so do a map rule on `/maps/` and an entry of `/dissent/`; `/refs/` has a badge. The drawer of a cell does not repeat it.
- **Removal.** The field goes when the proofs are checked here or the paper is refereed.
- **Also** on Asok–Bachmann–Hopkins's survey (arXiv 2607.26190; Konrad, 2026-12-22), whose theorems are announced with sketches. Its map rule
  stays `announced`; the Dissent entry on its footnote 1 is resolved, since what is unchecked is a proof and not what the statement means.

### 13.43 The atlas's own conclusions, and what the pages say of a value (SEO audit, 2026-12-22; implemented the same day)

- **`conclusion: atlas`** on an entry, family or table: no source read here states the value; the atlas concludes it from the
  results it cites, and the statement or sketch gives the argument. `status` stays the state of the mathematics (`proved`).
  The mark says **"concluded here"** (Konrad, 2026-12-23: our own conclusions get a mark of their own; until then "the atlas's conclusion"):
  the badge, the drawer, the cell's label, the group and stem pages, the item's answer line and its description. In the grid such a value has
  **∴** instead of ✓, and the status filter tells it apart (`?status=own`; `proved` still means all three kinds). Where another source of the cell
  states the same value, that one counts (`concludedHere` in `web/assets/grid-core.js`); a Lean proof stands above both. The cells files carry
  `conclusion: "atlas"` on the value. A correction settled by our argument alone (`resolution.basis: atlas`, §13.14) has the same words. A routine step from a stated result (an index
  translation, a sum of listed summands, a specialization) does not make a value the atlas's conclusion.
- **Counts "with a value"** count the groups whose whole integral value is shown over some base. A localized value and a value with
  an unknown part count as "known in part", beside it. Since 2026-12-23 an open group counts as open, also with a bound, and a group
  known only rationally as that: "1,425 more known in part" on the home page was every cell without a whole value. The cards, the
  sentence above a grid and "About these values" give counts that add up to each other (`valueCounts`, `completeness`; Playwright).
- **An open item with bounds** is described as "Partly known: …", never "Open: …" before the theorem it states.
- **A table's description** does not say that it is laid out as in its source.

### 13.44 The explainer (Konrad, 2026-12-22)

Konrad asked for "a little explainer": what the spectral sequences are, in plain mathematical language, and how the
computations in Rust are connected to the formalisation in Lean.

- **One page**, `/ext/explainer/`, labelled "In plain words" in the row of `/ext/`, `/ext/classical/`,
  `/ext/motivic-c/` and `/ext/large/`: it stands above the published tables, the atlas's two programs and Lean and
  belongs to none of them, so it is the one place where the three can be weighed against each other. The pages it
  serves link it: the lede of `/ext/`, of `/tools/` and of `/lean/`, and the Adams section of every stem page.
- **What it covers.** Pages, differentials and E∞ as the associated graded of a filtration, so that the
  number of surviving classes gives the order but not the group, and a count with differentials unknown only a bound; the classical Adams spectral sequence; its motivic form with the weight; the cofibre of τ as the
  algebraic Novikov spectral sequence (Gheorghe–Wang–Xu) and exactly what the step back to the sphere does not force
  (`research/stems-beyond-90.md` §4); one worked stem, 126, with the atlas's own bound and the
  better one counted from the dataset of Lin, Wang and Xu.
- **The three kinds of claim** are named as what they are: a published value with a locator, a table from an unreviewed
  program of the atlas, a Lean proof. The page says that nothing connects the Rust programs and Lean but the subject,
  what a bridge would need (a formal statement, a certificate, a checker) and that the only built piece is the Ext
  pilot in `lean/AtlasOfSpheres/Theory/Steenrod/`, whose certificates come from a Python program, for stem + filtration
  ≤ 20 classically and ≤ 16 over ℂ. Since 2026-12-23 the page names one connection: the resolution of `cmot` for stem + filtration
  ≤ 30, checked in Lean (`MotivicBitExt.lean`). It promises no roadmap. Values that only the atlas's programs have
  computed: §13.46.
- **Numbers** come from the tables (`web/site/ext.mjs`), never from prose; the module fails the build if stem 126 loses
  its bound or gains a value.

### 13.45 The first unknown stable stem (Konrad, 2026-12-23)

Konrad asked for a landing page with the question people type into a search engine as its heading: `/first-unknown-stable-stem/`, "What is the first
unknown stable stem?". Its answers in this order: the published table (stem 84), what the atlas has for stem 84, the first gap of the atlas (85), the stems 91 to 93
(conclusions of the atlas, `classical_stable_pi_91_lwx` and the entries after it), and the first stem with only a bound (94) and without one (178, with the table to stem + filtration 267). The build fails when the data no longer agree with the stems the prose names. Linked from
the list of stems on `/classical-stable/`, the pages of the stems from 84 to 94 and `/open/`.

The ranges for the 2-primary orders of the stems 91 to 173 (`data/ext/stem-ranges-lwx-2.json`, `/ext/large/#ranges`, the pages of the stems) are counted from the published data set
of Lin, Wang and Xu by `scripts/ext_published_ranges.py`, with two differentials settled from Isaksen–Wang–Xu (stems 92 and 109): a conclusion of the atlas like the bounds of §13.38, and no cells of a table.

### 13.46 Values computed only here (Konrad, 2026-12-23; the labels for tables built, the mark for a value not)

A value that only the atlas's own programs have computed may be published, with an indication that it was computed here and not checked against the
literature. It is weaker than a value from a preprint and better than none; an error in one does limited harm, since every value is to be proved in Lean
in the end. Such a value is never `citation_checked`: that level says that a cited statement was read. No value of this kind exists yet. The mark
(schema, pages, export) is built with the first one. A conclusion drawn from published tables, such as stem 84 or stem 91, is not of this kind: it
cites the tables and says that the reading is the atlas's.

**Two labels for computations** (Konrad, 2026-12-23; built on the Ext pages the same day):

- **"computation by the atlas"**: one of our own programs computed the table. It stands under the heading of every page with such a table: `/ext/classical/`, `/ext/motivic-c/`,
  `/ext/large/`, `/ext/mod-tau/` and below, `/ext/odd/` and below. A mark for a single value (above) takes the same words.
- **"Lean-verified computation by the atlas"**: Lean has checked the result as well, always with the range beside the label. Now: Ext over ℂ, classical Ext
  and the $E_2$ page of the cofibre of τ, each for $t\le30$ (`LEAN_TO` in `web/lib/ext.mjs`). In the lists each class in the range has the mark "Lean"; `web/test/ext.test.mjs` compares these classes with the places in the
  theorems. The theorems give the number of classes in a place, and over ℂ their τ-torsion, not names, weights, products or differentials, and the page says so.
  The page of a stable stem says under "On the Adams E₂ page" which of its classes Lean has checked, and that this does not prove the group (Konrad, 2026-12-23).
- **Kernel or compiled.** The second label may also stand on a run of our proved checker as a compiled program (`research/verified-programs.md` §8); then the page names it as
  one. "Proved in Lean" stays for what the kernel checked. No compiled run exists yet.
- **"concluded here"** (§13.43) stays for an argument of ours. `/ext/#labels` explains the three.

### 13.47 The odd primes (Konrad, 2026-12-23; `research/odd-primes.md`)

- **What.** The $E_2$ term of the Adams–Novikov spectral sequence of the sphere at the primes 3 to 23, computed by the atlas's program `oddnov`: `/ext/odd/` and one page for each
  prime. At an odd prime the motivic $E_2$ page over ℂ is the classical one with τ adjoined, so there is no motivic page.
- **Range.** Per prime what one run reaches: so far at most 4 minutes and 3.5 GB of memory; Konrad asked for an hour and 32 GB, which waits for the machine. `complete_to_stem` and `program_run`
  in the file say what was done; outside nothing is claimed.
- **File.** `data/ext/adams-novikov-P.json`, written by `scripts/odd_prime_tables.py` from the program's output: a row per class of filtration $s\ge2$ with its products by $p$, $\alpha_1$, $\beta_1$, the groups,
  and the published differentials with their sources. The line $s=1$ is the image of $J$ and is stated as a formula. Names only where Miller–Ravenel–Wilson's Theorem 2.6 fixes the class up to a unit, and for its
  products with $\alpha_1$ and $\beta_1$.
- **Groups.** The table is Ext, not homotopy. What is left in a stem is shown as an order only as far as the differentials are published (stem 108 at 3, 404 at 5, below $(p^2+p)q$ for $p\ge7$); at 3 it is shown as an
  upper bound to stem 158. No value of the atlas rests on it.
- **The program** has a section on `/tools/` (`#odd-primes`, Konrad, 2026-12-23): what it computes, how it works, what was checked, whose work it is. Its cost (read from `program_run` in the tables) is on `/tools/speed/#odd-cost`.
- **Known before.** Each page says to which stem the groups are published and by whom, and claims nothing as new but the range beyond.
- **Checks.** `tests/test_odd_prime_tables.py`: line 2 against the theorem, the products against each other, and the $p$-parts of the atlas's stable stems at 3 and 5.

### 13.48 The atlas says "we" (Konrad, 2026-12-23)

Like a research paper, the atlas speaks of itself as "we": Konrad and Claude, or the readers and the authors. No "I" for Konrad on the site, with one exception: the passage at the
top of `/about/` on who does what, in words Konrad approved, where Konrad speaks about their own part. The
sentences a contributor ticks in the form ("I agree …") keep theirs: there the reader speaks. Applied to the home page and `/about/`; other
prose follows when it is touched. The mark for what no source states is "concluded here" (§13.43).

### 13.49 What a reference says of itself (Konrad, 2026-12-23; implemented the same day)

A reference's `note` had mixed three things: what the work proves, how its notation translates, and how the copy that was read looked. It is
replaced by three optional fields, shown on `/refs/` in this order: **`contains`** (statements the atlas uses, with their numbers), **`notation`** (the work's
conventions in the atlas's terms) and **`read`** (version and pages, or "Not read"). `note` stays for a remark that fits none of them. Whose copy it was, hashes,
text layers, dates of receipt and the origin of a DOI belong in `docs/VERIFICATION.md`; `tests/test_references.py` refuses them here.

- **Published versions.** `venue`, `volume`, `pages`, `year` and `doi` are those of the published version where there is one; `read` says which version was read, and
  that the published one was not compared if it was not. The id keeps the year it was given.
- **The count of papers read** on `/`, `/about/` and `/refs/` is not a count of papers read in full: the first reading looked only for statements, not for proofs, and
  most papers were read in part.
- **`/data/spheres.bib`** has every reference as BibTeX.

### 13.50 Long pages split (Konrad, 2026-12-23)

"More machinery can be hidden in drawers or sub pages. Several pages have ultra long data sections that might be better off on their own pages."
Folding (§13.31) made the pages shorter to look at, not to load or to find something in.

- A page answers its question on the first screen. A list of more than about 40 long items keeps a line per item and gives each item, or each group of items,
  a page of its own. A drawer is for detail of one item.
- **Addresses stay.** An anchor that existed still arrives: either the line with the old id stays on the page and links on, or the page names the old anchors by
  their beginning in `<template id="moved" data-moved>` and `web/assets/download.js` forwards. Without JavaScript the reader lands on the old page, which links
  the new one.
- Built: `/lean/` (36,700 words to 4,600); `/corrections/` (46,500 to 3,200, and a page for each of 79 entries).
- Built: `/refs/` (47,000 words to 7,700), a page per work at `/refs/<id>/`. Citations keep linking the line, `/refs/#ref-<id>`: who follows one wants the work and its
  link. A work with fewer than 40 words of ours and fewer than 5 citing items has a page that is `noindex, follow`. `/open/` (14,000 words to 5,500), the groups not
  determined at `/open/groups/`. `/tools/` (2,800 words to 1,200), the running times and why `cmot` is fast at `/tools/speed/`.
- Built: `/notes/` (24,000 words to 2,000) and `/maps/` (18,000 to 2,500): a page per note, `/notes/<id>/`, and per map, `/maps/<id>/`, with its rules at
  `#rule-<id>`. The lines keep the ids of the notes and maps; `/maps/` forwards `#rule-…` and `#rules-…`.

### 13.51 The drawings beside the headings (Konrad, 2026-12-23; implemented the same day)

Konrad, on a first set of still drawings: "I like the look. Please figure out how to develop this into a consistent brand aesthetic such that each of
our main areas has one logo identity, i.e. one image for ext, another for lean, etc."; on a version with a round mark beside each heading as well:
"The faint backdrops make sense, they don't distract, but those globey logos are useless distractions". So an area has one faint drawing and no mark.

- **Where.** On ten pages (`BACKDROPS` in `web/site/frame.mjs`): `/ext/`, `/open/`, `/lean/`, `/tools/`, `/techniques/`, `/notes/`, `/corrections/`, `/refs/`,
  `/contribute/`, `/about/`. Not on `/` and `/maps/`, whose heads are full, and not on the pages below an area.
- **What.** One motif for one area, listed for readers on `/conventions/#the-drawings-beside-the-headings`. None stands for a value or a status.
- **How it is drawn.** `web/lib/backdrops.mjs` computes each as an SVG with one ink and three strengths of line, at every build, since the shelf of the
  sources and the Ext chart are made from the data. A new area gets a function there, not a file from elsewhere.
- **How it is shown.** As a CSS mask over the brand colour, so one file serves light and dark (`web/assets/style/23-backdrops.css`). It begins where the
  introduction ends and fades towards it, so it is never under the introduction. None below 64rem (75rem on a narrow page or one with its sections on the left),
  on paper, or with forced colours. Without script and `aria-hidden`; it does not move.
- The logo, the favicon and the signs of the atlases (§13.30) stay as they are.

### 13.52 The stable stems 0 to 29: generators, products, reasons (Konrad, 2026-12-23; implemented the same day, to stem 20 and then to 29)

Konrad: "shouldn't we also be able to fully deduce the first 20 stable stems on our own from our spectral sequence computations [...] a single source of
truth prevents divergence and mistakes."

- **Computed here, at 2.** `scripts/low_stems.py` writes `data/ext/low-stems-2.json` from our own tables: which classes survive, the columns under
  multiplication by $h_0$, the products by $h_1$ and $h_2$. Input: Ext over ℂ with its weights and the differentials of the cofibre of τ. The program stops if a
  differential is undecided. Up to stem 28 none is. The columns are the 2-primary groups of the atlas in every stem 1 to 29,
  but for one hidden extension by 2 in stem 23 ($4\nu\bar\kappa=\eta^3\bar\kappa$).
- **Why 29.** Into stem 29 goes one $d_3$, from the class at (30, 6), whose value is a multiple of τ. These tables do not see it; the ledger proves that it is not zero (rule C of
  `research/tau-multiples.md`, which also uses published $d_2$), and one target is possible. The program takes it from there, as `LEDGER`. From stem 30 on some differentials are open in the ledger too.
- **No gap is read as a zero.** The file of the cofibre leaves $h_1$-towers out. A class whose image is not in it gets its differential from the tower or by Leibniz, or the program stops.
  A first version took "not in the file" for "no differential" and kept $Pe_0$ in stem 25; the comparison with the groups showed it.
- **From 30 to 60 from published data** (2026-12-25). `stable_elements_30_to_60`: the classes of the $E_\infty$-page of Isaksen, Wang and Xu with their hidden extensions by 2 (`data/ext/iwx-classical-einfty-2.json`, written by `scripts/ext_reference.py`), and Toda's names at 3. The page says that this is not our
  computation. $\{x\}$ is an element detected by $x$. `tests/test_stable_elements_30.py` compares the orders with the columns of the file and with the groups.
- **At odd primes.** The image of J by its formula, and the rest from `adams-novikov-P.json`.
- **Read in sources.** What a computation cannot give or does not show: the names, which are a convention; which element of a class a name means; products hidden in Ext
  ($\eta\rho$, $\sigma\mu$, …); that no extension by 2 is hidden. Two element tables, `stable_elements_to_20` and `stable_elements_21_to_28`, and relations, most from Toda 1962, p. 189 and Theorem 14.1.
- **Compared.** `tests/test_low_stems.py`: the groups, the order, class and filtration of every generator, and Toda's products by powers of η and ν where the
  classes show them. So a slip in a transcription or in a program fails a test.
- **Basis.** In stem 8 we take $\eta\sigma$ and $\varepsilon$, as each is a product or a class of its own; Toda takes $\bar\nu$ and $\varepsilon$.
- **Site.** The section "Generators" on the page of a stem (`web/site/elements.mjs`): element, order, Adams class, what it is; the products that land in the stem, those that
  are zero, and where its generators lead. The note `two_primary_outside_j_to_stem_20` says what the image of J leaves at 2;
  `two_primary_outside_j_21_to_28` does so for the later stems.
- **One copy.** The drawer of a cell and the page of Toda's table take their line of generators from the element tables; the notes on the cells that repeated them are gone.

### 13.53 The unstable groups: generators at 2 in stems 1 to 32, and 33 to $S^9$; at the odd primes (Konrad, 2026-12-23; from stem 20 on 2026-12-25)

- **Data.** The element tables `unstable_elements_stems_1_to_7`, `unstable_elements_stems_8_to_13` and `unstable_elements_stems_14_to_19` (base `two_primary`): Toda's generators on $S^2$ to the first stable sphere $S^{k+2}$, from his Chapters V to VII, X and XII. Two fields are new.
  `suspends_to` is the suspension: an element, an integer times one, a sum of these, or `0` (**E100**, **E101** if it does not lie one sphere up). An element that is itself a sum has its name in parentheses. `hopf_invariant` is what the source states, up to sign.
- **Read, then checked.** No program of ours computes unstable groups, so the source is the base here, unlike in §13.52. The check is the exact sequence of $E$, $H$ and $\Delta$ at 2:
  the suspensions determine the order of $\pi_{n+k+1}(S^{2n+1})$ for every $n$, and this has to be the order in the same table. A changed suspension fails the test
  (tried 2026-12-23 in stems 1 to 7: 35 of 35 such changes; in stems 1 to 13, with the rule $E(\alpha\circ\beta)=E\alpha\circ E\beta$ as a second test: 197 of 222; in stems 1 to 19: 616 of 711; the other
  ones change only which of several elements has the image, which the orders do not show, and rest on the text). The orders are also compared with the values of the atlas, and on the first stable sphere with `data/ext/low-stems-2.json`.
- **At the prime 3.** `unstable_elements_3_primary_stems_1_to_19`, after Toda's Chapter XIII, on the integral base with a completion at 3, so that E098 compares it with the values. Even spheres by his splitting (13.1), with the Whitehead products as names.
  Five groups of order 3 on odd spheres have no named generator there; they have the names $\alpha^*_4$, $\alpha^*_5$ of Toda (2003).
- **At 3 in the stems 20 to 45, and at 5 to 19 in the stems 1 to 42.** `unstable_elements_3_primary_stems_20_to_32` and `unstable_elements_3_primary_stems_33_to_45` after the diagrams of Toda (2003), `unstable_elements_5_primary_stems_1_to_42` and its siblings for 7, 11, 13, 17 and 19 after Toda (1965).
  A class without a name in the source that he describes as an image of $P$ is called $P(Q^m(\xi))$, and the test compares its degree with $m$ and $\xi$. Multiples and double suspensions are known up to a unit; the generators are chosen so that they hold exactly.
  Tests for all of them: `tests/test_unstable_elements_odd.py`.
- **Two names for one element.** The unstable tables end in stable elements with the names of their sources. To stem 28 each is matched with a generator of §13.52: an equal one is an alias, one that agrees only up to other elements
  stands in the field `called` with `up_to`, and the page of the sphere writes ≡. The build stops at a name below stem 30 that is not matched. In the stems 30 to 32 all are matched but $\overline{\nu\bar\kappa}$ and $\bar{\bar\sigma}$: with $\eta_5$ and $\eta\rho_{31}$ they generate the stem, but which combination of $\kappa_1$, $\{q\}$ and $\eta_5$ each is, no source we read says.
- **Site.** The page of a sphere lists its generators: order, suspension, stable image, Hopf invariant. The page of a stem says on which sphere an element with a stated Hopf invariant appears, also where the stable group is 0. The drawer has the line
  "Generators", marked "at the prime 2".
- **One value of our own.** $E(\eta_2\varepsilon')=0$: Toda leaves it open up to $\eta_3^2\mu_5$, and the note of the element has our argument.
- **Later sources.** Where Toda leaves a relation or the single summands open, the table follows Mimura and Toda (1963) for $\kappa_7$ and Yang, Hirato, Lee, Miyauchi, Mukai and Ohara (2026, Table A.2.1 and B.1.9) for the rest.
  Stem 20 is after Mimura and Toda (1963), the stems 21 and 22 after Mimura (1965): `unstable_elements_stems_20_to_22`. The stems 23 and 24 are after Mimura, Mori and Oda (1975), with relations of Oda (1979): `unstable_elements_stems_23_to_24`; from stem 25 on they are after Oda (1979), compared with Yang et al. (2026): `unstable_elements_stems_25_and_26`, `unstable_elements_stems_27_and_28`, `unstable_elements_stems_29_and_30`, `unstable_elements_stem_31` (with the two groups he left open after Inoue and Mukai (2012)).
  Stem 32 is after Oda for $n\leq8$ and Miyauchi and Mukai (2017) from $n=9$ on: `unstable_elements_stem_32`. Stem 33 is entered where the groups are known with their generators, to $S^9$: `unstable_elements_stem_33_low_spheres`,
  without the suspensions out of $S^9$ (the page says "not listed"); a test of its own compares it with the exact sequence. The $\eta_4$ of Miyauchi and Mukai lies in stem 32 and is called $\eta_5$ on the pages, since our $\eta_4$ lies in stem 16.
  There several suspensions are known only up to other elements; the note of the element says up to which.
  $\eta^{*\prime}$ and $\eta^*_{16}$ are chosen in their brackets so that no summand $\sigma\mu$ appears in their suspensions; the notes of the elements say so.
- **Not there.** At 3 the stems from 46 on, at 5 to 19 those from 43 on; at 2 stem 33 from $S^{10}$ on and the stems after it; a Hopf invariant that the source does not state is left empty, not computed.

### 13.54 The split groups as motivic spaces (Konrad, 2026-12-24)

- **Three atlases.** `motivic_sl`, `motivic_sp` and `motivic_exceptional`: $\pi_{a,b}(G)$ for $\operatorname{SL}_n$, $\operatorname{Sp}_n$ and the split, simply connected $G_2$, $F_4$, $E_6$, $E_7$, $E_8$, defined over $\mathbb{Z}$ and pulled
  back to the base. $n$ is the size of the matrices (even for $\operatorname{Sp}$), or the rank. Each group has a page, degree $i=a-b$ across and weight $b$ up; $\pi_{a,b}$ is the $b$-fold contraction of the sheaf $\pi_i$. SL and Sp have the
  row $n=\infty$ of §13.36. The bases are those of `motivic_unstable`; no value over $\operatorname{Spec}\mathbb{Z}$ is known to us.
- **Values.** Written with the sheaves of the sources: $\mathbf{K}^{\mathrm{Q}}$, $\mathbf{K}^{\mathrm{Sp}}$, $\mathbf{GW}$, and in the first unstable degree an extension with a term $\mathbf{S}$, $\mathbf{T}$ or $\mathbf{T}'$. A contraction $(\mathbf{T}_n)_{-j}$ has a symbol
  of its own. Where the sources give the sheaf and the rules of contraction, but not the contracted sequence, the value is marked as our conclusion (§13.43).
- **$\operatorname{SL}_2=\operatorname{Sp}_2$ has no values of its own.** The first column is an equivalence to $\mathbb{A}^2\smallsetminus0=S^{3,2}$, and its map rule (`level: sheaf`) carries the values of that page over. This is where the values are kept, not where they come from: $\pi_1$ is computed on the sphere (the group gives that it is abelian), $\pi_2$ on the group $\operatorname{Sp}_2$ (Asok–Fasel). The rules and the two results at $S^{3,2}$ say so.
- **Maps.** `complex_betti` to `classical_su`, `classical_sp` (the size is halved) and `exceptional`; `evaluation` to `motivic_unstable`, for the exceptional groups $G_2\to G_2/\operatorname{SL}_3\simeq S^{6,3}$ only; `stabilization` onto the row $\infty$.
  No real realization: over $\mathbb{R}$ the points are the split real form, and we know no comparison theorem.
- **Lean.** `Interface/MotivicGroups.lean` names the spaces `MotSL`, `MotSp`, `MotG2` (and `MotSpin`, §13.56), and the sheaf `KQSheaf` of Quillen K-theory; a value whose sheaf has a Lean form is stated on them. $F_4$ to $E_8$, the stable groups and the maps have no statement yet. The atlases have no goal on `/progress/`.

### 13.55 Two pictures of the atlases (2026-12-24)

Konrad, 2026-12-24: with seven atlases of groups (eight since §13.56) the one map of the atlases had become a tangle. `web/site/concept-map.mjs` draws two pictures instead.

- **The overview** (`/`, `/maps/`, `assets/atlas-map.svg`). The theories across, as on the board of the console; the groups, the spheres and the stable spheres down. The atlases of groups are two boxes, split and compact, so a map they share is one arrow. Its label links the page of the map, or, where it stands for several, their section of `/maps/`. The maps between compact groups (inclusions, spin coverings) are left out; `/maps/` lists them.
- **The floors** (`/maps/` only, `assets/atlas-floors.svg`). A plane for each theory, the same kind of space in the same place on each: a map between theories goes straight down. On the $C_2$ floor the places of the split groups are marked "no atlas yet".
- **The selector.** The groups stand in two rows, a split group above its compact form. On a phone the rows are columns.
- A new atlas needs a place in both pictures; without one the build stops.
- Since §13.57 the overview has a third box, the groups with an involution, and the $C_2$ floor and the selector a row of them.

### 13.56 The split spin groups (Konrad, 2026-12-24: "Split Spin groups first, then the C₂ groups")

- **`motivic_spin`**: $\pi_{a,b}(\operatorname{Spin}_n)$, $n\geq3$ the rank of the split quadratic form, with the row $n=\infty$; otherwise as in §13.54. It stands above $\operatorname{SO}(n)$. The simply connected group and not $\operatorname{SO}_n$, because
  $\operatorname{SO}_n$ is not $\mathbb{A}^1$-connected; from degree $2$ on the two have the same homotopy sheaves.
- **Small $n$ has no values of its own**: $\operatorname{Spin}_3=\operatorname{SL}_2$, $\operatorname{Spin}_5=\operatorname{Sp}_4$ and $\operatorname{Spin}_6=\operatorname{SL}_4$ take theirs along map rules of the kind `inclusion`; $\operatorname{Spin}_4$ and $\operatorname{Spin}_8$ have
  direct-sum rules.
- **The stable range is ours in one step.** The source states it for $\operatorname{SO}(n)$; the covering carries it over from degree $2$ on, and the contractions are applied to it (§13.43).
- **The first unstable sheaf** (2026-12-25). For odd $n=2m-1\geq9$, after Wendt: an extension of $\GWsh^0_{m-1}$ by a cokernel $\mathbf{D}_m$ whose defining map the source does not compute. For even $n=2m\geq10$, by our own argument: an extension of $\GWsh^0_m$ by a quotient $\mathbf{D}'_m$ of
  $\KMW_m\oplus\KMW_{m+1}$, the first sheaf of $\operatorname{Spin}_{2m+2}/\operatorname{Spin}_{2m}$. $\mathbf{D}$ and $\mathbf{D}'$ are our names.
- **Maps.** `complex_betti` to `classical_so` (through the covering), `evaluation` $\operatorname{Spin}_n\to Q_{n-1}$ for $n\geq4$, `stabilization`, `inclusion` of $G_2$ in $\operatorname{Spin}_7$. In Lean the group is `MotSpin` (2026-12-25): the even units $u$ of the Clifford algebra of the split form that preserve the vectors and have $u\bar u=1$, for every ring; that this is the simply connected group scheme is not proved there.

### 13.57 The groups with an involution (Konrad, 2026-12-24: "Split Spin groups first, then the C₂ groups")

- **Four atlases on the $C_2$ floor**, `c2_su`, `c2_spin`, `c2_sp`, `c2_exceptional`: $\pi^{C_2}_{i+b\sigma}(G)$ for the compact group $G$ with the involution of the split form, which is complex conjugation on the complex points. $n$ counts as for the compact groups. Other
  real forms are other involutions on the same group; they have no atlas (`research/motivic-groups.md` §9).
- **Weight 0 is the homotopy of the fixed points**, a maximal compact subgroup $K$ of the real points. For $\operatorname{SU}(n)$, and for $\operatorname{Sp}(n)$ from degree $2$ on, this is a map rule of the kind `fixed_points` (the fixed points of $\operatorname{Sp}(n)$ are $\operatorname{U}(n)$, so in degree $1$ the map to $\operatorname{SU}(n)$ does not exist); where $K$ is a product or another group, a direct-sum rule. For
  this a direct-sum rule may have one summand, and over $C_2$ the summands from classical atlases are read over their own base (`Atlas.direct_sum`).
- **Weight $b\geq1$.** The stable range of $\operatorname{SU}(n)$ is $\pi_{i-b+1}(\mathrm{KO})$, from Atiyah's K-theory with Reality. For the other groups there are only the degrees $0$ and $1$ in small weights and what the exceptional isomorphisms give.
- **Our own steps** (§13.43): no source was found that states these groups. The entries name what was read and what we conclude.
- **Maps.** `c2_betti` from the split groups, `underlying` to the compact ones, `fixed_points`, `evaluation` to `c2_unstable`, `stabilization`, and `inclusion` for the exceptional isomorphisms.
- **Lean** (2026-12-25). $\operatorname{SU}(n)$ with complex conjugation and $\operatorname{Sp}(n)$ with conjugation by $i$ are $C_2$-spaces (`C2SUPi`, `C2SpPi`), and their values are stated; $\operatorname{Spin}(n)$, the exceptional groups and the maps are not. A cell with $a=b$ is only a pointed set there (`research/lean-weaker-statements.md`).

### 13.58 The printed tables over ℝ (2026-12-25)

- **What.** Differentials and hidden extensions as Belmont and Isaksen print them (arXiv 2001.03606v1, Tables 4, 5, 7, 8 and 12 to 17), on `/ext/motivic-r/`: the ρ-Bockstein spectral sequence from Ext over ℂ to Ext over ℝ, then the
  Adams spectral sequence. File: `data/ext/motivic-r-belmont-isaksen.json`, typed by hand; classes in TeX, with the paper's names.
- **What not.** No $E_\infty$ page: the paper has it only as charts, and the atlas does not read charts. No value of the atlas rests on the tables.
- **Check.** `tests/test_motivic_r_tables.py` computes the degree of every monomial and compares it with the printed place, and the target with what the differential or extension asks for. It found one misprint (`belmont_isaksen_table_7_tau_power`).
- **Computed again** (2026-12-25). `scripts/ext_motivic_r.py` computes a minimal resolution over the ℝ-motivic Steenrod algebra to stem + filtration 45 and coweight 13 (5 seconds), and `data/ext/motivic-r-2.json` keeps the ρ-Bockstein
  differentials by degree. `tests/test_ext_motivic_r.py` checks the Adem relations on $H^*((B\mu_2)^3)$, the resolution modulo ρ against our table over ℂ (488 generators), all 62 rows of Tables 4 and 5, and all 75 rows of Tables 7 and 8. The comparison is
  by degree. The other direction (2026-12-26): all 621 differentials of the program follow from the rows of Tables 4 and 5 by multiplication, and its hidden $h_0$- and $h_1$-extensions to stem + filtration 40 and coweight 12 from those of Tables 7 and 8, but for one
  row missing in Table 8 (`belmont_isaksen_table_8_missing_row`). Extensions that depend on the choice of a lift are not counted.
- **Ext over ℝ** (2026-12-25), `/ext/motivic-r/classes/`, file `data/ext/motivic-r-generators-2.json` of the same program: the generators over $\mathbb{F}_2[\rho]$ in stems 0 to 30, stem + filtration below 40, coweight at most 12, with the power of $\rho$ that kills them and
  their products by $h_0$ and $h_1$. The name is that of the class over ℂ to which a generator reduces (the data of Isaksen, Wang and Xu), two names where the degree has two classes. Closer to the end of the resolution (45) long bars are cut off; runs to 50 and 56 agree with
  45 in the stored range. A test compares the free generators with the classical Ext (Dugger–Isaksen, Theorem 4.1).
- **Stable groups over ℝ** (2026-12-25): `r_stems_by_realization` and `r_stems_12_13_by_realization`, the 2-completed $C_2$-equivariant groups carried over by `bgi_iso`; `conclusion: atlas`. A test compares their orders with Ext: equal in coweights 4, 5 and 8 to 12,
  at most that in 6 and 7, where Adams differentials are known.

### 13.59 The real forms of the groups (Konrad, 2026-12-25: "Yes, build the table of real forms")

- **A page, not an atlas**: `/real-forms/`. A real form is homeomorphic to $K\times\mathbb{R}^d$, $K$ a maximal compact subgroup, so there is no new homotopy: the page reads the groups of $K$ off the atlases of the compact groups when the site is
  built. It lists the 17 real forms of $G_2$ to $E_8$ with their groups to degree 23, the seven classical families with a formula, and the forms of $\operatorname{SO}(8)$ as an example.
- **Data** (`real_forms`): one item per source, one verification, a row per form: `compact` (its compact form), `subgroup` ($K$ in LaTeX), `factors` (the simple factors of $K$, each an atlas and a size, or an expression in a family), `circles`, `quotient`, `euclidean` ($d$), `index`
  (the number in the name), `real_rank`, `split`. Such a table adds no value to a cell.
- **E105**: the dimensions do not add up, or the index is not $d-\dim K$, or a form is listed twice.
- **The sum** over the factors is integral where every factor is known integrally; else the parts at 2 and 3 are shown as far as every factor has them. $\pi_1$ follows from the circles and the finite quotient; this step is ours.
- **Compared at every build**: the groups of the five split forms with weight 0 of `c2_exceptional`, where both are known. The build fails if they differ.
- **Links** from the pages of the compact groups and of the groups with an involution, and from `/maps/`. No entry in the menu.

## 14. Contributions and moderation (implemented 2026-12-04, live since 2026-12-06; votes until 2026-12-23)

Decisions of Konrad, 2026-12-04: accepted contributions are committed and the site rebuilt by the
server itself; pending
submissions are public with metadata only; the Claude API has a hard cap of $5 per day.

### 14.0 Prior art (searched 2026-12-04)

No interactive, citeable database of homotopy groups of spheres was found. What exists:

| Project | What it does | What we take from it |
|---|---|---|
| Wikipedia, *Homotopy groups of spheres* | static tables of $\pi_{n+k}(S^n)$ and stable stems | nothing beyond the values (secondary source) |
| Isaksen–Wang–Xu, *Stable homotopy groups of spheres: from dimension 0 to 90* (and the PNAS summary, arXiv 2001.04247) | the reference table of classical and $\mathbb{C}$-motivic stems to 90 | a table import (TODO) |
| Isaksen's Adams charts (Wayne State), Belmont–Isaksen ($\mathbb{R}$-motivic), Guillou–Isaksen ($C_2$ stems $s\le25$), Wilson–Østvær ($\mathbb{F}_q$) | charts and tables in papers, no database | table imports with locators |
| SpectralSequences/`sseq`, SeqSee, MassProg | compute and draw Ext and spectral sequences | a "computed by" provenance kind later; not a competitor |
| π-Base (topological counterexamples) | community database; contributions as GitHub issues that must cite a peer-reviewed reference; automated deduction from theorems | the reference requirement for submissions; deduction ≈ our transport along maps |
| LMFDB knowls | per-version review status with reviewer and timestamp; public issue reporting | review state per version; the public submissions list |
| Manifold Atlas (MPIM, now offline) | wiki plus separately refereed pages | the split between the editable atlas and refereed pages (here: Lean proofs instead of referees) |
| erdosproblems.com and its GitHub database | problem status tracked in a data file, forum per problem, status updated by maintainers | open-problem status with dates; the `/open/` roadmap |
| Google DeepMind *formal-conjectures* | open conjectures stated in Lean 4 + mathlib, with categories and "formal_proof" links | the Lean roadmap could export our conjectures in that shape |
| Lean HoTT library | $\pi_3(S^2)\cong\mathbb{Z}$ and the Hopf fibration formalized in HoTT, not in mathlib | the first classical Lean targets are genuinely new for mathlib |
| Asok–Østvær survey, Wickelgren–Williams introduction, Voevodsky's open problems (2002) | the curated open questions of the field | seeds for `/open/` |

### 14.1 Suggesting data ("Add information")

- Every cell drawer and every item page has **Add information**. It opens `/contribute/`, a form
  prefilled with the atlas, the cell (target, source), the base and the item, all of them editable:
  someone who clicked a stable cell may switch to the unstable atlas, or from motivic to classical.
- The only required fields are a **literature reference** (free text, plus an optional arXiv id or
  DOI or URL) and a **description** in plain words of what is in there. Optional: proposed value,
  status, locator, and the submitter's name (for credit) and e-mail (private, for questions).
- One checkbox, the consent (version 2, Konrad 2026-12-04, as hAInrich2 D30/D48): the sender is at
  least 18, dedicates what they write to the public domain under **CC0 1.0** (so it can enter the
  CC BY 4.0 dataset; in Germany copyright cannot simply be waived, CC0 is the waiver with a fallback
  licence), and agrees to the storage the privacy notice describes. The server accepts only
  version 2 and stores `consent` and `licence` with the submission. Age is not checked; there are no
  accounts. Reading stays open to everyone.
- Submitting puts it in the **moderation queue**; the answer page gives the submission's address.
- Spam: no CAPTCHA yet (Konrad). Same-origin check, a honeypot field, size limits, a per-address
  and a global rate limit (checked and counted in one step, PLAYBOOK §3.6), no links rendered as
  links before moderation.

### 14.2 Moderation and the Claude draft

- `/mod/` behind Caddy `basic_auth` (as compete and hAInrich2): the queue by state, each submission
  with all its fields (name and e-mail only here), and the actions **Draft with Claude**,
  **Validate**, **Validate and accept**, **Reject** (with a public reason), **Retry publishing**.
  Without a draft the YAML box starts from the item the submitter came from (`replace`) or from a
  skeleton entry filled from the form.
- **Draft with Claude** (`service/drafting.py`) sends the submission's mathematical fields (never
  name or e-mail), an excerpt of the dataset, the schema and the conventions to `claude-opus-5-5` (adaptive
  thinking, effort `high`, streaming, server-side `fallbacks: "default"`). The model may fetch the
  cited source (`web_fetch`, at most 4) and search for it (`web_search`, at most 3); the dataset part
  of the prompt is cached so the server-side steps re-read it cheaply. The excerpt
  (`service/draft_context.py`, since 2026-12-21; until then the whole dataset, which outgrew the 1M-token
  context with submission #1) holds, in this order and until a budget of 150 000 tokens for the whole prompt
  is used (estimated at 1.8 characters a token): the atlases and the vocabulary ids; the submitter's item
  as it stands in the file; the items that already name the submission's source (URL, repository, DOI,
  arXiv id); the items that name the submitter's item; the references these cite; the atlas's other items;
  the ids of everything not shown. `tests/test_draft_context.py` builds the prompt for a submission on every
  item, with every field at its limit, and fails over the budget. The page shows what the draft saw, and
  an error as a sentence with the API's own message below; a request the API refuses outright (a 4xx on
  the first request) frees its booking. The answer is a contribution
  in YAML plus notes: what was read (version, pages), where the statement was found, what is open.
  Every drafted item is `verification: unverified` with a note naming the submission.
- **Cost**: before each call $1.50 is booked in the ledger against the daily cap ($5, UTC day), in
  one transaction with the check; afterwards the real cost (list prices, cache and search included)
  replaces the booking. One call can cost more than its booking; the cap then blocks further calls
  that day, so the overrun is bounded by one call. `/mod/ledger` lists every call.
- A **contribution** is `changes: [{action: add|replace, collection, item}]` (the collections entries, families,
  tables, rules, map rules, references, problems, errata and, since 2026-12-21, efforts; at most 20 changes;
  `scripts/atlas/contrib.py`, CLI `scripts/apply_contribution.py`). Applying inserts entries at their
  canonical position, reformats canonically and validates; **Validate** shows the findings and the
  diff of `data/atlas.yaml`; **accept** is refused while the validator reports an error.
- `citation_checked` still needs a human who read the locator (CLAUDE.md, the one rule).

### 14.3 Report a mistake (Konrad, 2026-12-23; it replaces the expert votes)

Until 2026-12-23 each statement had two buttons, ✓ confirm and ⚑ doubt, with anonymous counts, one vote per browser. Konrad ended them:
one link "Report a mistake" instead.

- The link stands beside "Add information" on every item page, every map rule and in every cell drawer. It opens the same form with
  `about=mistake`: other words (`reportMistake` in `web/assets/lists.js`), and the literature reference is optional, since the reader
  may have no other source than the atlas's own. Without JavaScript the form keeps its first wording and asks for a reference.
- The report is a submission like any other (`submissions.about = 'mistake'`): same queue, same consent, same limits. That it reports a mistake is
  public at once, its description after the decision. `/mod/` marks it, and the prompt of the Claude draft says so.
- What the votes had stored is deleted: `Store` drops the table `votes` when a service starts, `app.js` removes `spheres-token` and
  `spheres-votes` from the browser. Copies in the backups go with the backups' age. `/votes/doubts/` and `/votes/confirmations/`
  forward to the form.

### 14.4 Public pages

- `/contribute/`: the form; prefilled from the drawer or an item page, every field editable.
- `/submissions/`: every submission, newest first, filterable by state (pending, accepted, rejected);
  pending ones show date, cell, reference; decided ones also the description, value, locator, the
  reason, the credit name, and what they became (links to the items).
- The list of submissions is read at runtime from `/api/*` (`connect-src 'self'`, `form-action
  'self'` in the CSP). Without the service the list says that it could not be loaded.

### 14.5 Architecture (as implemented)

- `service/` in this repo, Python 3.13 standard library HTTP servers behind Caddy (web on 127.0.0.1, mod on a
  socket file only Caddy can open, so no other local service reaches it past `basic_auth`), one
  SQLite database (`service/store.py`), no access log, three processes with their own users:
  - `service.web` (public `/api/*`: submit, submissions, health): no key, no way
    out. Same-origin check (`Sec-Fetch-Site`, `Origin` as fallback), honeypot field, size limits,
    rate limits checked and counted in one step (submissions 10/h per address and 200/day overall).
  - `service.mod` (`/mod/*`): the only process with the Anthropic key and a way out (to
    `api.anthropic.com`). Forms carry an HMAC token and need `Sec-Fetch-Site: same-origin`.
    Accept refuses a contribution that marks an item above `unverified` unless the moderator ticks
    that each cited statement was read at its locator and says what was read; the publisher appends
    that note to `docs/VERIFICATION.md` in the same commit.
  - All three: at most 16 (web), 8 (mod) handler threads, a 30 s socket timeout per connection;
    rate limits count an IPv6 client by its /64 (hAInrich2 D26).
  - `service.publish`: the only process with the GitHub deploy key and the only writer of the
    docroot. Per accepted submission: reset its clone to `origin/main`, apply and validate again,
    commit as "Atlas of Spheres moderation" (message names the submission, never the submitter),
    push (one retry from a fresh fetch), `site/build-server.sh` (uv sync, npm ci when the lock
    changed, `site/build.sh`, rsync into the docroot), then `published` with the commit or `failed`
    with the reason. A retry after a failed build does not commit again.
- Konrad's own deploy becomes a rebuild request (`DEPLOY_MODE=rebuild` in `site/deploy.sh`): HEAD
  must be `origin/main`; the Lean audit goes to `/srv/spheres/incoming/`, `incoming/rebuild` is
  touched, the publisher builds `origin/main`. Until the server runs the publisher,
  `DEPLOY_MODE=files` uploads as before and refuses a tree whose `data/` differs from `origin/main`,
  and a tree built with the write path: that server has no `/api` and its CSP forbids fetch and forms,
  so the tree is built with `SPHERES_WRITE=0` (no "Add information", no "Report a mistake", the two pages
  say the write path opens soon).
- The services' code is delivered separately by `site/deploy-app.sh` (an allowlist of `service/` and
  `scripts/atlas/` into `/srv/spheres/app`, owned by `admin`, so no service can rewrite code it runs;
  dependencies only from the hashed `service/requirements.txt`, wheels only), which restarts the three
  units and checks that each stays up.
- Local: `uv run python -m service.dev` serves `dist/`, `/api` and `/mod` on one port with a fake
  Claude (the Playwright smoke runs against it); `--real-claude KEY_FILE` costs money.
- E-mail addresses are deleted six months after the decision; names are kept as credit.
- The server side is a patch for the server repo (role `spheres`); legal texts
  (privacy, Impressum) are updated in the same commit as the code and go live with it.

## 15. Contracts and Lean extraction (Konrad, 2026-12-04)

Konrad: "adhere as much as possible to design by contract and be able to extract as much
consistent Lean code out of our data as possible". Architecture accepted the same day, built in
the order of §15.8. The standards are those of the EiPy notes (code quality, design by contract,
TDD skill): ruff and mypy `strict`, contracts on the pure core, validation at the boundary.

### 15.1 Two layers, two kinds of failure

- **Boundary** (YAML, contributions, the service's requests): schema and validator. A problem
  there is a *domain error*, reported as a finding (E0xx/W0xx) or an HTTP error; never a contract
  violation, never an `assert`.
- **Core** (everything after a clean validation): pure functions on a typed domain (§15.3) with
  pre- and postconditions and invariants (§15.4). A violation is a bug in this repository and
  fails hard. Scripts, service and site build are the imperative shell around the core.

### 15.2 Values are terms

`value` is a term in a small language. Its text form is the `plain` notation the atlas already
used, so data and contributions keep their format: `plain` is parsed (`scripts/atlas/terms.py`),
`latex` stays the display form (rendering the term gives the same up to braces), and the sheaf
form `{sheaf, index}` is shorthand for a sheaf symbol. Lean is rendered from the term.

```
term   := sum
sum    := ext ("+" ext)*              direct sum
ext    := quot ("." quot)*            extension "A . B": 0 → A → X → B → 0 (not an isomorphism)
quot   := power ("/" n)*              A/n = A ⊗ ℤ/n, so Z/24 is ℤ/24 and K^M_3/2 is K^M_3/2
power  := "(" term ")" "^" n  |  "(" term ")" "^_l"  |  atom     ^_l: ℓ-adic completion
atom   := "0" | "Z" | "Z_l" | "Z_" prime | "?" | symbol | "(" term ")"     Z_2: the 2-adic integers
symbol := a name from vocabularies.symbols, with its indices (integers, or @{expr} in families)
```

- **Symbols**: the sheaves (`vocabularies.sheaves`, with `normalize` and `evaluations`; `#` is
  slot 0) and `vocabularies.symbols`, each with an id, a plain pattern with numbered slots
  (`GW^#0_#1`, `pi^s_#0`, `stable pi_{#0,#1}`), LaTeX with the same slots, a description and a
  `role`: `sheaf`, `group` (a named group with no cell of its own, e.g. `mu_#0`), or `cell` (a
  reference to a cell of another atlas, with `cell: {atlas, target, source}`: `pi^s_k` is cell `k`
  of `classical_stable`, `stable pi_{a,b}` cell `(a,b)` of `motivic_stable` over the same base;
  comparisons resolve it to that cell's value). In M8 each symbol gets its Lean rendering
  (`lean`, §15.5). E053 reports a broken pattern.
- **ℓ-adic completion** (étale atlas, 2026-12-04): `(A)^_l` is $A^\wedge_\ell=A\otimes\mathbb{Z}_\ell$ for a finitely
  generated $A$, rendered `(\mathbb{Z}/24)^\wedge_\ell`; `Z_l` is `(Z)^_l`, $\mathbb{Z}_\ell$. The prime $\ell$ is a
  parameter of the base `l_adic` and is never evaluated, so `(Z/12)^_l` stays as it is. Normal form: completion is
  additive, $0\mapsto0$, $\mathbb{Z}\mapsto\mathbb{Z}_\ell$, $\mathbb{Z}/p^e\mapsto(\mathbb{Z}/p^e)^\wedge_\ell$ (kept
  per prime power, so `(Z/12)^_l` equals `(Z/4)^_l + (Z/3)^_l`), idempotent, $\mathbb{Z}_\ell/n=(\mathbb{Z}/n)^\wedge_\ell$;
  these parts count as concrete (two different forms differ for some $\ell$), and an extension involving them is split
  only when its quotient is free. In Lean `Z_l` is `ℤ_[ℓ]` and `(A)^_l` is `TensorProduct ℤ A ℤ_[ℓ]`; ℓ is bound only by
  the base `l_adic` (or a map into it), elsewhere a completion has no statement.
- **$p$-adic integers** (2026-12-04): `Z_p` for a concrete prime (`Z_2`, `Z_3`; `Z_4` is an error) is
  $\mathbb{Z}_p$, rendered `\mathbb{Z}_{2}`, its own summand of the normal form ($\mathbb{Z}_p/n=\mathbb{Z}/p^e$ with
  $p^e$ the $p$-part of $n$). It belongs only to items completed at $p$ (§13.11, E035); in Lean it is `ℤ_[p]` in a
  classical item completed at $p$ (§5.7) and has no rendering elsewhere.
- `?` is the unknown value (open cells). A `plain` that does not parse is kept as free text, gets
  no Lean statement and is compared as text; the validator lists these (W067), so that they
  shrink. (On 2026-12-04 all 185 values parse.)
- **Normal form.** The finitely generated abelian part (sums, powers and quotients of `0`, `Z`,
  `Z/n`) is normalized to ℤ^r ⊕ ⊕ ℤ/p^e (primary decomposition); the remaining summands
  (symbols, extensions, unknowns), normalized recursively, form a sorted multiset; sheaf
  `normalize` rules apply (`K^MW_0` is `GW`). Two values are *equal* when their normal forms are,
  *different* when both are concrete and the forms differ (so `Z/24 + Z/3` equals
  `Z/8 + Z/3 + Z/3`, and `Z/24` differs from `Z/12`), and *incomparable* otherwise. W063 and W065
  report *different*; *incomparable* is W066; a side that is `?` is never a conflict. An
  extension `A . B` of known groups is replaced by `A + B` only when it must split (`B` free, or
  `A` and `B` finite of coprime orders); `Z . Z/2` stays opaque (it is ℤ or ℤ ⊕ ℤ/2). `A/1` is 0.

### 15.3 A typed domain

After validation the plain data is built once into frozen dataclasses (`Atlas`, `Entry`,
`Family`, `Rule`, `MapRule`, `Table`, `TableCell`, `Note`, `Value` holding a `Term`, `Cell`,
`Base`, `MapDef`) in `scripts/atlas/domain.py`. The core works on these, never on dicts; the
browser bundle and the Lean files are rendered from them. Constructing them checks the invariants
that the validator has already established (ids unique, references resolved, indices in the
kind's domain); a failure there means the validator missed something.

### 15.4 Contracts

One library: `deal` (`pre`, `post`, `ensure`, `raises`, `safe`, and `InvContractError` for the
domain's invariants). Not mixed with icontract. Not used: `deal.has()` and `deal.pure`, which at
run time swap `sys.stdout`, `sys.stderr` and `socket` for the whole process during each call; that
broke the validator's output and would be unsafe in the threaded service. Purity is kept by the
structure (the core takes data and returns data). The contracts are fed by Hypothesis property
tests over the atlas's own vocabulary (`tests/test_contracts.py`). Contracts on, at least:

- terms: `parse(render_plain(t)) == canon(t)` (`canon` flattens nested sums, as the parser does);
  normal form idempotent, well-formed (`nf_ok`) and invariant under reordering of sums; `compare`
  symmetric, and equal normal forms are `equal` or `open`; rendering total on well-formed terms;
  `prime_powers` multiplies back to `n`, in coprime prime powers;
- expressions: the compiled function reads only the allowed names (`names_read`); Python and Lean evaluate a
  condition to the same truth value (checked in the Lean build, §15.6);
- Lean rendering of expressions, indices and groups (`lean_terms.py`): the text has balanced parentheses, no Python
  syntax, and closed arguments (`paren_arg`); no hypothesis or instance twice; bound and iso statements are not
  empty and have no `?`. Tests read the text back with an evaluator of their own (`tests/test_lean_terms.py`): a condition
  has the same truth value in Lean as in Python, a group is the one that `orders` computes;
- `transform` (maps between kinds): the image carries the target kind's index names;
  stabilization keeps the stem;
- `weaker` and every derivation step: the derived status and verification are never stronger
  than those of any premise;
- `resolve`: the picked candidate is among the candidates and no other is more specific;
- `apply_contribution`: the result validates, and ids not named in the contribution keep their
  values;
- Lean rendering: the human-owned proof region is unchanged by a rewrite.

Contracts stay on in tests, the validator and the service. The site build switches them off in the process that makes
the bundle (`deal.disable()`, since 2026-12-17); the validator runs beside it in its own process and keeps them.

### 15.5 Lean for every item and atlas

- **Placeholders per atlas kind** in `Core.lean` (motivic unstable as now; motivic stable,
  classical stable, the C₂ and étale atlases), and one placeholder per `group`/`sheaf` symbol.
- **Classical unstable uses mathlib**: `π_ i (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1)`
  (`Mathlib/Topology/Homotopy/HomotopyGroup.lean`); these statements mention no placeholder, so
  `proved` is reachable for them.
- **Groups**: `Z` is `ℤ`, `Z/n` is `ZMod n`, `+` is `×`, `0` is `Unit`; an isomorphism statement
  is `Nonempty (G ≃+ T)`; an extension `A . B` is `IsExtension A G B` (defined in `Core.lean` for
  groups as an injective map and a surjective map with image = kernel; a placeholder for sheaves).
- **Statements**: an entry or table cell is one theorem; a family or rule is a theorem quantified
  over its parameters with its `where` condition as a hypothesis (the expression language maps to
  propositions over `ℤ`; an index slot over `ℕ` takes `Int.toNat e` with the hypothesis `0 ≤ e`);
  a map rule states that the map is bijective on the cells it covers; maps are placeholder
  homomorphisms between the cells' groups.
- Files: `lean/AtlasOfSpheres/<Atlas>/…` per atlas, generated with the marker blocks of §5.2.

As built (`scripts/atlas/lean.py` with `lean_terms.py` and `lean_maps.py`, from the typed domain, 2026-12-04):

- Files: `Unstable/S_p_q.lean` for motivic unstable entries (as before), `<Atlas>/Entries.lean`,
  `Tables.lean`, `Families.lean`, `Rules.lean` for the others, `Maps.lean` for map rules.
  Declarations are named by item id; a table cell is `<table>.<cell>`, e.g.
  `ClassicalUnstable.toda_unstable_table.n3_i5 : Nonempty (Additive (SpherePi 3 5) ≃+ ZMod 2)`.
- Every item with a term value that is not open gets a statement (an open one with bounds states its bounds, §5.7), whatever its entry's
  `lean.status`; that field now says how far a *human* formalization has got (`stub`, `partial`,
  `proved`), and E071 requires a statement where it is not `none`.
- A symbol's `lean` is a pattern: `{k}` is the base field, `#i` an index over ℤ, `nat#i` one over
  ℕ (`Int.toNat` with the hypothesis `0 ≤ e`); E053 checks that its slots exist. Cell symbols need
  none: they become the cell of their atlas (`pi^s_3` is `StableStem 3`).
- Rules are quantified over the kind's indices as ℤ, with the kind's cell conditions and the
  `where` condition (coordinates such as `m` substituted) as hypotheses; over the classical
  unstable atlas they take `[NeZero i.toNat]`, so `π₀` (not a group) is excluded. Over the unstable C₂
  atlas a value is stated for `Additive (C2Pi p q a b)` with `[NeZero (a - b)]`, the value 0 as
  `Subsingleton (C2Pi p q a b)`, which needs no group and holds for `a = b` too. Map rules
  state `Function.Bijective`, `Injective`, `Surjective` or a section of the real map (a placeholder `AtlasMap` until
  2026-12-15; a rule of a map without a definition has no statement) (`stabClassical`; `motivicStab` for
  `stab_motivic` out of the abelian level of a motivic sphere and `c2StableFixedPoints` for
  `fixed_points_c2_stable`, since 2026-12-11; the function `motivicStabSet` for `stab_motivic` out of a cell that may be
  a sheaf of sets, and `motivicComplexSet` for `complex_unstable` out of one, since 2026-12-20); a map out of an unstable C₂ cell is a real function (`c2FixedPoints`, and
  `c2Stab` for `stab_c2`; the placeholder `AtlasFun` until 2026-12-10), stated only as bijective, injective or
  surjective; another map out of it has no statement yet. The map's index
  transform (always affine) is read off `kinds.py`.
- A `completion` map rule states `∃ e : TensorProduct ℤ A ℤ_[ℓ] ≃+ B, ∀ x, e (x ⊗ 1) = etaleCompletion … x` with
  `(ℓ : ℕ) [Fact ℓ.Prime]` bound from the target base `l_adic`; over the classical atlas it takes
  `[Nontrivial (Fin i.toNat)]` so that mathlib's `HomotopyGroup.commGroup` applies ($\pi_0$, $\pi_1$ excluded).
- No statement (6 of 197 on 2026-12-04): `F^A1(1)` (a sheaf of non-abelian groups), the two
  Spec ℤ entries (the placeholders live over fields), the open family `pi1_s1_gm_open`, and the
  two map rules that hold "after 2-completion".
- `lake build` checks all 191; `sync_lean_stubs --status-from-lean` audits all 191 (all `sorry`:
  cited, none proved yet).

### 15.6 Derivations are data, and Lean checks them

The engine (`model.candidates`, `resolve`, transport) returns **derivations**: a conclusion (cell,
base, level, term, status, verification) and how it was reached (`entry`, `table`,
`family_instance`, `rule_vanishing`, `rule_iso`, `normalize`, `evaluate`, `transport`) from which
premises (item ids, parameter values, the map rule used). The site's "why" and the Lean output
render the same derivation.

In Lean, cited items are theorems whose proof is `sorry` (proof obligations); every derived value
becomes a theorem **proved from them** without new `sorry` (`fam 3 2 (by decide)`, composition of
`≃+` along a bijective map). The axiom audit then tells "cited" from "derived from cited X, Y"; if
the Python engine derives something its premises do not give, `lake build` fails. The same build
checks the expression language: for each family and rule, `decide` evaluates the `where` condition
on the window's cells, and the cell lists must equal Python's.

What this does not do: prove any A¹-homotopy theory.

### 15.7 Codes

W066 values incomparable (normal forms differ only in opaque parts); W067 value kept as free text
(no term). Existing W063/W065 now compare normal forms. E084 a map rule with property `completion` on a
map that is not an ℓ-completion. E034, E035, W068: localized values (§13.11). E069: a value breaks an exponent
rule (§2.4.1). W043: an announced value differs from another on its cell (§2.2.1).
E085, W086: map rules `nonzero` and `image_in` against their cells (§13.12).
W087: the history of a problem not in the order of time (§13.13).
W092: mathematics outside `$…$` in a title (UX review 2026-12-07).
E094: an open value bounded `nonzero` where a value or a vanishing rule says 0 (§2.3.1). E104: the order of a $p$-primary torsion ill-formed or contradicted (§2.3.2).
E088, E089: citation roles and second-hand attributions (§13.10). E091: a citation of a source not yet seen that is not second hand (§13.10).
E048: an erratum inconsistent: a disagreement with fewer than two sources, a resolution that does not name what settles it and on whose word, or a correction of a paper not among the sources (§13.14).
E056: a value that is not torsion where an exponent rule with an unnamed bound holds (§2.4.1).
W065 also for a cell that differs from the direct sum of its summands (§2.4.2).
E081: a map rule's or implication's localization misplaced (§13.19).
E036, E037: `Q` outside a rationalized item; a rationalized value with an integral, finite or $p$-adic summand (§13.20).
E038, W039: a completion at $\eta$ outside a motivic atlas, or on a base where it is the $\ell$-completion; E095: a base
rule ill-formed; W065 also for a base rule against the target base's own value (§13.29).
E096, E097: an exact sequence contradicted by its groups, or ill-formed (§13.33).

### 15.8 Order (milestones M5–M9)

- **M5 — Code quality.** ruff (E, F, I, UP, B; line length 80) and mypy `strict` in `check.sh` and
  CI. *Done when* both pass on every Python file. (Done 2026-12-04.)
- **M6 — Value terms.** `scripts/atlas/terms.py` (parser, normal form, renderers), symbols
  vocabulary, migration of every value, W063/W065/W066/W067. *Done when* the browser bundle shows
  the same values as before and every table cell is a term. (Done 2026-12-04: the bundle is
  byte-identical apart from its build stamp; every value parses.)
- **M7 — Typed domain and contracts.** `domain.py`, the core on it, `deal` contracts of §15.4,
  property tests in pytest. *Done when* mypy strict and the contract tests pass. (Done 2026-12-04:
  the validator builds the domain after every clean run; the contracts of §15.4 are on; Hypothesis
  found one bug, a malformed term for an opaque extension tensored with ℤ/n. The engine,
  `model.candidates` and transport, still reads the plain data: it moves onto the domain with M9,
  which rewrites it to return derivations.)
- **M8 — Lean for all items.** Placeholders per kind, statements for entries, table cells,
  families, rules and map rules in every atlas. *Done when* `lake build` passes and
  `sync_lean_stubs --check` covers all items. (Done 2026-12-04: 191 statements, see §15.5.)
- **M9 — Derivations as certificates.** Derivations in the engine and the bundle, derived
  theorems proved from cited ones, the `decide` cross-check, audit classes. *Done when*
  `lake build` passes with no `sorry` outside cited items.
