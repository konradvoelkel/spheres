# Atlas of Spheres — Specification

The rules of the repository `spheres` as they hold now. Section numbers are stable: code, data and notes cite them
(`SPEC §2.4.2`). Why a rule is as it is stands in `docs/DECISIONS.md`, what is still to build in `TODO.md`, how to run,
release and repair things in `docs/MAINTENANCE.md`. When text and code disagree, the code is what runs: correct one of the two.

The site: **https://spheres.konradvoelkel.com**.

---

## 0. Purpose and non-goals

**Purpose.** Curated, citeable, machine-checked atlases of what is known about the homotopy groups of spheres, one atlas per
homotopy theory (motivic, $\eta$-periodic, classical, $C_2$-equivariant, étale; unstable and stable), and about the groups acting on
spheres (§13.1). For each group: the value, or the best known bounds or extension; the hypotheses; the literature with
theorem-level locators; the techniques used; and what the result says in the other atlases along the maps between them.

**Non-goals.**
- Not a computation engine: no spectral sequence solver, and no derivation beyond the small, explicit set of declared rules (§2.4)
  and the transport along maps (§13.5). One exception: the programs that compute Ext tables, whose output is checked against the
  literature or by Lean. A program never enters a differential by itself: a differential is an item with its source, or with a
  written argument of ours that says so (§13.38, §13.46).
- Not a reproduction of published charts. The atlas records groups with sources at locators, the steps by which stable groups are
  computed as far as they connect its atlases (§13.38), and the elements of the groups with the relations between them (§13.39).
- The Lean track (§5) states what the atlas says on definitions from mathlib, TauCeti or its own files, and proves what it can.
  It is not a general formalization of $\mathbb{A}^1$-homotopy theory. Nothing may be called "proved in Lean" while its statement or
  proof depends on `sorry` or on an axiom other than Lean's three standard ones.

---

## 1. Mathematical conventions (normative)

Every item is read under these conventions. The site states them for readers at `/conventions/` (`web/content/conventions.md`);
the two texts must agree. `conventions_version` in the YAML pins them: a change of convention raises it and needs a script that
migrates the data. The indices of the other atlases are in §13.1, those of all maps in `scripts/atlas/kinds.py`.

### 1.1 Spheres

$$S^{p,q} := S^{p-q}_s \wedge \mathbb{G}_m^{\wedge q}, \qquad p-q \ (\text{simplicial degree}),\quad q \ (\text{weight}).$$

So $S^{1,0} = S^1_s$, $S^{1,1} = \mathbb{G}_m$, $S^{2,1} \simeq \mathbb{P}^1 \simeq \mathbb{A}^1/\mathbb{G}_m$,
$\mathbb{A}^n\smallsetminus 0 \simeq S^{2n-1,n}$.

In text, the letter $s$ means the topological degree (the stem) of the stable groups $\pi_{s,w}(\mathbb{1})$ and $\pi^{C_2}_{s,w}$;
the simplicial degree is written $p-q$. **Exception, a trap:** in the conditions of the unstable motivic and $C_2$ atlases (`where`,
§2.3, §2.4) the names `s` and `w` stand for $p-q$ and $q$.

**Unstable means $p \ge q \ge 0$, $p\ge1$ and $a \ge b \ge 0$.** A sphere with $p<q$ would need a negative number of simplicial
circles and does not exist as a space. Indices outside this range are an error (E030), except in an entry with `regime: stable`.

### 1.2 Homotopy sheaves and groups

- $\pi_{a,b}(X)$ is the Nisnevich sheaf on $\mathrm{Sm}_k$ associated with
  $U \mapsto [S^{a,b}\wedge U_+, X]_{\mathbb{A}^1,*}$. For $a-b\ge1$ and $X$ pointed and connected,
  $\pi_{a,b}(X) \cong \big(\pi^{\mathbb{A}^1}_{a-b}(X)\big)_{-b}$, the iterated contraction (Morel; the locators read are in
  `docs/VERIFICATION.md`).
- `level`: `sheaf` (the sheaf) or `sections` (its value on the base, the group $[S^{a,b},X]$ over $k$). The classical, étale and
  $C_2$ atlases have sections only (E033).
- `group_kind`: `pointed_set` when $a-b=0$; `group` (possibly not abelian) or `abelian` when $a-b=1$; `abelian` when $a-b\ge 2$
  (E031).

### 1.3 Coordinates (the grid's axes)

For $\pi_{a,b}(S^{p,q})$:

| name | formula | meaning |
|---|---|---|
| topological stem | $k := a-p$ | what **complex** realization sees: $\pi_a(S^p) = \pi_{p+k}(S^p)$ |
| weight shift | $t := b-q$ | |
| Milnor–Witt stem | $m := k-t = (a-b)-(p-q)$ | what **real** realization sees: $\pi_{a-b}(S^{p-q})$ |

The grid of a sphere plots **$x = m$, $y = t$** ("Milnor–Witt view"): Morel's connectivity region is the half-plane $x<0$ and
Morel's computation the column $x=0$. The other view plots **$x=k$, $y=t$** ("topological view"). Stabilization sends the cell to
$\pi_{k,t}(\mathbb{1})$; in the stable atlases $m=s-w$.

### 1.4 Value vocabulary

Formulas use KaTeX with one shared macro set, `web/katex-macros.json`: `\KMW` ($\mathbf{K}^{MW}$), `\KM` ($\mathbf{K}^M$), `\GW` and
`\GWsh` ($\mathbf{GW}$, the second for the hermitian $K$-theory sheaves `\GWsh^j_i`), `\W`, `\Gm`. The sheaves with an id are in
`vocabularies.sheaves`, the other named groups in `vocabularies.symbols` (§15.2).

Rules for contractions: $(\mathbf{K}^{MW}_n)_{-1} = \mathbf{K}^{MW}_{n-1}$, $(\mathbb{G}_m)_{-1} = \mathbb{Z}$, $\mathbb{Z}_{-1} = 0$. Written
once: $\mathbf{K}^{MW}_0 = \mathbf{GW}$ and $\mathbf{K}^{MW}_{n} = \mathbf{W}$ for $n<0$ (`normalize` of the sheaf, with its locator). The
validator applies the last two; a contraction is made by hand and entered as an item that cites what it uses (`derived_from`,
`via: contraction`).

### 1.5 Bases and hypotheses

A base has `properties`; an item names the base over which it is stated and what more it needs, `base: {id, requires}`. An entry of
`vocabularies.requirements` says by `satisfied_by` which properties meet it. An item holds over its own base, and over every base of
its atlas that specializes it (`specializes`, transitively) and meets all its requirements. Over its own base it is shown even
where the base alone does not give a requirement: with the mark † and the hypothesis (§13.24).

| base id | what it is | notes |
|---|---|---|
| `perfect_field` | a perfect field $k$ | the general base of the motivic atlases |
| `char0_field` | a field of characteristic 0 | specializes `perfect_field` |
| `alg_closed` | an algebraically closed field | specializes `perfect_field` |
| `C`, `R` | $\mathbb{C}$, $\mathbb{R}$ | both with a complex embedding, $\mathbb{R}$ also with a real one |
| `number_field` | a number field $F$ | complex embedding; real places vary |
| `p_adic_field` | a finite extension of $\mathbb{Q}_p$ | motivic stable atlas only (§13.18) |
| `F_q` | $\mathbb{F}_q$ with **$q$ odd** | results that depend on $q \bmod 4$ require `q_1_mod_4` or `q_3_mod_4` |
| `char2_field` | a field of characteristic 2 | not assumed perfect, so it specializes nothing |
| `Spec_Z`, `Spec_Z_p` | $\operatorname{Spec}\mathbb{Z}$; $\operatorname{Spec}\mathbb{Z}_{(p)}$, $p>5$ | not fields: theorems over perfect fields do **not** apply |
| `C2` | the group $C_2$ | the equivariant atlases |
| `integral` | spaces, integrally | the classical atlases |
| `two_primary`, `three_primary` | the group completed at 2, at 3 | §13.11; not a specialization of `integral` |
| `p_geq_5`, `p_geq_7`, `p_geq_11` | 2, 3 inverted; 2, 3, 5 inverted; 2, 3, 5, 7 inverted | §13.41 |
| `l_adic` | $\ell$-completed | the étale atlas (§15.2) |

Requirements: `perfect`, `infinite`, `char_ne_2`, `char_ne_3`, `char_0`, `char_pos`, `nonreal`, `finite_cd_level_4`, `cd_le_2`,
`contains_quad_closed`, `contains_alg_closed`, `q_1_mod_4`, `q_3_mod_4`, `residue_char_odd`, `hko_eta_2`; their exact meaning is the `label` in the data. A
base's optional `characteristic` (0, a prime, or `{at_least: n}`) is used by the coefficients view (§13.15).

Most unstable cells over `Spec_Z` are open or empty. That is an honest answer, and the site shows it.

---

## 2. Data model (`data/atlas.yaml`)

One YAML file, edited by hand, is the single source of the atlas data; the large Ext tables are files of their own in `data/ext/`
(`data/ext/README.md` says how each was made). The schema is `schema/atlas.schema.json`; the first line of the YAML file binds it
for editors. `scripts/fmt_atlas.py` (ruamel round trip) keeps a canonical order of keys. It expects the entries in the order
atlas, target, source, base, id; it reports an entry out of order and does not move it. The checks fail on unformatted data.

Ids match `^[a-z0-9_]+$`, at most 80 characters, and are never reused. Ids of references, sheaves and symbols may have capitals
(`^[A-Za-z][A-Za-z0-9_]*$`).

### 2.1 Top level

```yaml
schema_version: 2
conventions_version: 2
title: Atlas of Spheres
license: {data: CC-BY-4.0, code: Apache-2.0}
atlases: [...]        # §13.1: id, label, kind, path, bases, display; optional description, default_target, default_base
vocabularies: {bases, requirements, technique_categories, techniques, maps, sheaves, symbols}
references: [...]     # §2.6
rules: [...]          # §2.4
map_rules: [...]      # what a map does on a region, §13.5, §13.12, §13.19
families: [...]       # §2.3
tables: [...]         # values of a published table, §13.5, §13.10
entries: [...]        # §2.2
# optional from here on
sequences: [...]              # exact sequences, §13.33
element_tables: [...]         # elements, §13.39
relations: [...]              # relations between elements, §13.39
real_forms: [...]             # §13.59
notes: [...]                  # §13.7
problems: [...]               # §13.13
errata: [...]                 # §13.14
efforts: [...]                # formalizations and tools, §13.17
formalization_targets: [...]  # §13.17
```

`vocabularies.symbols` is optional too. `release`, `commit` and `built` appear only in the published `atlas.json`: the build writes them.

The vocabularies:

| vocabulary | fields (optional ones in italics) |
|---|---|
| `bases` | `id`, `label`, `symbol`, `properties`, *`description`*, *`specializes`*, *`localization`* (§13.11, §13.41), *`characteristic`* |
| `requirements` | `id`, `label`, `satisfied_by` |
| `technique_categories` | `id`, `label`: foundations, realization, comparison, spectral_sequence, operations, obstruction, localization, geometric |
| `techniques` | `id`, `label`, `category`, *`description`*, *`references`*, *`summary`*, *`example`* (each `{text, citations, verification}`, §3.1) |
| `maps` | `id`, `label`, `kind`, `from`, `to`, `requires_property`, `to_base` (a base or `same`), `citations`, `verification`, *`bases`*, *`description`* (§2.5) |
| `sheaves` | `id`, `latex`, `plain`, `indexed`, *`constant`*, *`description`*, *`normalize`* (`when`, `to`, `ref`, `locator`), *`evaluations`* (the value over one base: `base`, `when`, `latex`, `plain`, `note`, `citations`, `verification`; *`mod: true`*: of the sheaf modulo every $m\geq1$, §13.24) |
| `symbols` | `id`, `plain`, `latex`, `role`, *`cell`*, *`lean`*, *`description`* (§15.2) |

### 2.2 Entry

One group, one item. An example with the optional parts:

```yaml
- id: pi_3_2_of_s_2_1
  atlas: motivic_unstable
  title: Unstable motivic Hopf map group
  target: {p: 2, q: 1}                # S^{2,1} ≃ P^1; the index names are those of the atlas kind
  source: {a: 3, b: 2}
  base: {id: perfect_field, requires: []}
  level: sheaf                        # sheaf | sections
  group_kind: abelian                 # pointed_set | group | abelian
  regime: unstable                    # unstable | stable_range | stable
  status: proved                      # proved | announced | conditional | conjecture | open_unknown
  value: {latex: '\GW', plain: GW, generators: [{latex: '\eta', note: 'class of the Hopf map'}]}
  statement: >-
    $\pi_{3,2}(\mathbb{P}^1)\cong\GW$, generated by $\eta$.
  sketch: Contract the central extension twice.
  techniques: [{id: contractions, role: primary}]       # primary | contributory | verification
  citations: [{ref: Morel2012, locator: 'Theorem …', note: …, role: original}]
  derived_from: [{entry: pi1_p1_extension, via: contraction}]
  implications: [{via: complex_unstable, property: iso, at_base: C, note: '…'}]
  verification: {level: citation_checked, by: …, date: 2026-12-04, note: …}
  lean: {status: none}
  added: 2026-12-04
```

- **Required:** `id`, `atlas`, `title`, `source`, `base`, `level`, `group_kind`, `regime`, `status`, `value`, `statement`, `techniques`,
  `citations`, `verification`, `lean`, `added`. **Optional:** `target` (absent in the stable atlases), `sketch`, `conditional_on`,
  `derived_from`, `supersedes`, `implications`, `localization` (§13.11, §13.20, §13.29), `conclusion: atlas` (concluded here, §13.43).
- **`value`** is either `latex` with `plain` (a term, §15.2), or `sheaf` with `index`. Optional: `zero`, `generators` (`latex`, `note`),
  `extension` (`sub`, `quotient`, `central`, `split: yes|no|unknown`, `note`; for display), `bounds` (§2.3.1, §2.3.2). `?` is allowed only for
  `open_unknown` (E042).
- **`conditional_on`** names entries, or efforts (§13.27); it is non-empty exactly when the status is `conditional` (E040).
- **`derived_from`** items name one of `entry`, `family`, `rule`, `table`, and `via`: contraction, specialization, hopf_iso, fiber_sequence,
  suspension, realization or other. **`supersedes`** names the entry this one replaces on its cell.
- **`implications`**: `via` (a map id) and `property` (iso, injective, surjective, split_surjective, nonzero, zero, unknown), optional
  `at_base`, `qualifier`, `localization` (§13.19), `note`, `citations`. The target cell is computed (§2.5).
- **`citations`**: `ref`, `locator`, `note`, `role` (transcribed_from, original, exposition, confirmation), `second_hand` (§13.10).
- **`lean`**: `status` (none, stub, partial, proved), `declaration`, `file`, `statement`, `mathlib_targets`. The status says how far a hand-made
  formalization of an entry has got; every item gets its generated statement whatever it says (§15.5). With `none`, the
  declaration, file and statement must be absent (E072).

**Why `verification` is separate from `status`.** `status` is the state of mathematics: is it proved? `verification.level` is the
state of *this atlas*: has someone checked that the cited theorem says what the item says? An item can be `proved` and
`unverified`, and the site shows both. New content starts `unverified`. It becomes `citation_checked` only after the cited
statement was read at its locator, with who and when (`by`, `date`; E045) and a line in `docs/VERIFICATION.md` that says what was read.
There is no expert-review level (Konrad, 2026-12-07): the next step is a Lean proof, and the site marks an item "proved in Lean" when all
its statements are proved (§5.3).

#### 2.2.1 Status `announced`

`status: announced` is a result its authors stated without a proof, e.g. a note that announces values proved later in a memoir
(Oda 1977, Mimura–Mori–Oda 1974). Order of strength: proved > announced > conditional > conjecture > open_unknown
(`model.STATUS_ORDER`), so a value derived from an announced one is at most announced.

- Like `proved`, it needs a citation with a locator (E041): the announcement itself.
- An announced value may sit on the same cell, base and localization as a value of another status, from another item: no E060.
  Two announced values there are one. At equal origin the resolver prefers the other value (§2.4). **W043**: the two values differ.
- Shown as `✓*` in the grid, with a dotted badge "announced", in the legend, the status filter, the contribution form and the
  conventions. In Lean it is treated like `proved`: a cited statement whose proof is `sorry`.

### 2.3 Families (parameterized entries)

Many results are uniform in the indices. A family is cited, verified and tagged once, and expanded into the cells of the
`display` window at build time.

```yaml
- id: morel_line
  atlas: motivic_unstable
  title: Morel's computation on the Milnor–Witt line
  params: [s, q, b]                          # single letters
  where: 's >= 2 and q >= 1 and b >= 0'
  target: {p: 's + q', q: 'q'}
  source: {a: 's + b', b: 'b'}
  base: {id: perfect_field}
  level: sheaf
  status: proved
  value: {sheaf: KMW, index: 'q - b'}        # or latex and plain with templates: '\mathbb{Z}/@{two_part(k)}'
  …                                          # statement, techniques, citations, verification, added as in §2.2
```

Required: `id`, `atlas`, `title`, `params`, `where`, `source`, `base`, `level`, `status`, `value`, `statement`, `techniques`, `citations`, `verification`,
`added`. The parameters run over the integers that can reach the window; if two parameter values give the same cell, the first
found counts. For an atlas of groups with a stable row they may also be $\infty$ (§13.36). W052: a family without a cell in the window.

**The expression language** (`scripts/atlas/expr.py`) serves `where`, indices and the templates `@{expr}`. Expressions are parsed with
Python's `ast` against a whitelist, never evaluated with `eval`: integers; names; `+`, `-`, `*`, `%`, unary `-`; `//` by a positive
constant; comparisons, also chained; `and`, `or`, `not`; and these functions, `prime_part` of two arguments and the others of one:

| function | value | in Lean (§15.5) |
|---|---|---|
| `adams_m(k)` | Adams' $m(2s)$ for the stem $k=4s-1$, the denominator of $B_{2s}/4s$ (24, 240, 504, 480, 264 for $k=3,7,11,15,19$; J(X) IV); an error for other $k$ and above 2003 | `adamsM k` |
| `landweber_b(n)` | Landweber's $b_n$ (Ann. of Math. 89, 1969, §2): with $a_n=2^{\theta(n)}$, $\theta(n)=\#\{0<k<n: k\equiv0,1,2,4 \bmod 8\}$, it is $2a_n$, or $4a_n$ for $4\mid n$; for $n\leq2000$ | none |
| `two_part(n)` | the largest power of 2 dividing $n$ | `twoPart n` |
| `prime_part(p, n)` | the largest power of $p$ dividing $n$, for $n\neq0$ | `primePart p n` |
| `is_prime(n)` | false below 2 | `Nat.Prime (Int.toNat n)` |
| `factorial(n)` | $n!$, for $0\le n\le1000$ | `factorialZ n` |
| `gcd24(n)` | $\gcd(n,24)$ | `gcd24 n` |

An expression has at most 4,000 characters and 60 levels. Where a function or `%` is not defined, or a family or a sequence would try more than 3 million combinations of its parameters, the item gets E050.

An item that needs a function without a Lean rendering has no statement (category `expression`).

#### 2.3.1 Bounds of open values

An open value may say what is known, in `value.bounds`: `contains` (subgroups), `surjects_onto` (quotients), `nonzero: true`, `order`
(§2.3.2), `note`. In a family these texts may hold templates in its parameters, evaluated per cell:

```yaml
  value:
    latex: '?'
    plain: '?'
    bounds:
      contains: ['\mathbb{Z}/@{adams_m(8*s - 1)}']
      note: 'the image of $J$, of order $m(@{4*s})$'
```

- The validator compiles every template; a function outside its domain on a cell of the window is an error too (E050).
- Every candidate of a cell carries its bounds. The drawer shows them as "Known", a family page shows the templates, a table page
  the bounds of each cell.
- `nonzero: true` (Konrad, 2026-12-07) says that the group is not 0 where the source names no subgroup or quotient (Ivanov–Mikhailov–Wu:
  $\pi_i(S^2)$ and $\pi_i(S^3)$ for $i\geq2$); the note says why. Shown as "≠ 0"; in Lean `Nontrivial G` (§5.7). **E094**: such a bound on a cell where
  an entry, table cell, family or vanishing rule says 0, on a shared base and in the same localization.

#### 2.3.2 The order of a group whose structure is not known (Konrad, 2026-12-23)

A spectral sequence often gives the order of a group and not the group (Baer 2026, arXiv 2609.23984, Tables 2–5: the 2-primary part of
$\pi_{n+s}(S^n)$, $s\leq50$). An open value may say so in `value.bounds.order`:

```yaml
    order: {p: 2, log_min: 6, log_max: 8}   # 2^6 ≤ order ≤ 2^8; both the same: the order is known
```

- **Meaning.** The order of the $p$-primary **torsion** of the group. So it also makes sense beside a free summand, and a source that gives orders of
  finite groups only says nothing on the others. `log_min` left out is 0, `log_max` left out is no upper bound; one of the two is required.
- **Base.** The integral base, or the one that is the $p$-primary part. Never on a value rationalized, with a characteristic inverted, or completed at
  another prime.
- **E104.** $p$ not a prime, `log_min` above `log_max`, or a wrong base; a value on the cell (entry, table cell, family, vanishing rule; also the
  integral value against the $p$-primary base, and the other way round) whose $p$-primary torsion has another order; two such statements with no order in
  common. It does not compare with `contains` and `surjects_onto`.
- **Shown** in "Known": "2-primary torsion of order $2^8$", "of order between $2^6$ and $2^8$", in the drawer and on the pages of the cell, the item and the
  table. The cell stays open and shows "?". The cells file carries it as `bounds.order`. An order stated on the $p$-primary base stands in the drawer on
  the default base too, with its source, unless the whole group is shown there.
- **Two orders on one cell.** An order that the atlas concludes may stand beside the range of a source that it narrows (no E060). The cell shows
  the narrower range; the wider one stays under "All values here" and in "Known" on the default base. A range that we narrow by an argument of
  our own is an item of its own with `conclusion: atlas`, and the source's table keeps the source's range (`tests/test_baer_counting.py`).
- **Transport** along an isomorphism keeps it, like the other bounds. **Wild guesses** keep to it (§6.3).
- **Lean.** On the $p$-primary base the statement is that $G\otimes\mathbb{Z}_p$ has $p^e$ elements, or $p^e$ with $e$ in the range (§5.7). The group stays open.

An order of $2^1$ is the group $\mathbb{Z}/2$, and is entered as this value.

#### 2.3.3 The group is open, the bound is settled

An open item with bounds makes two statements: that the group is not known, and what is known of it. `status: open_unknown` is the first; the
second is read off the bounds, and there is no field for it.

- **What counts.** `contains`, `surjects_onto`, `nonzero` and `order`. A bound is entered only when the cited source proves it, or when the atlas
  concludes it from the results it cites; the item then has `conclusion: atlas` (§13.43). Bounds that are only a `note` settle nothing in this sense.
- **The words** are "order" (every order stated is exact), "order bounds" (some order is only a range) or "bound" (anything else), with "proved" or
  "concluded here".
- **Where.** The item's page, the lists of open groups, the group and stem pages and the lists of items show two badges, "group open" and, for example, "order
  concluded here". The answer line says "open; order concluded here: …"; the drawer says it in the row "Status" and beside the bounds of other
  sources. The grid shows "?" and nothing more.
- **Bound only.** An item whose cells all take their value from other sources keeps the one badge "bound only": there the group is not open.
- **What does not change.** The cell is open everywhere: in the list of open groups, the counts, the status filter, the wild guesses and in Lean, where no
  statement calls it proved.

### 2.4 Rules and the value of a cell

A rule states a relation or a region, not one value. Fields: `id`, `atlas`, `title`, `kind`, `where` (over the coordinates of the atlas
kind), `base`, `status`, `statement`, `techniques`, `citations`, `verification`, `added`, and per kind:

| `kind` | what it says | its own field |
|---|---|---|
| `vanishing` | the groups of the region are 0 (`morel_vanishing`: $m<0$ over perfect fields) | |
| `isomorphism` | the groups of two spheres agree in the region (`hopf_iso`: $\pi_{a,b}(S^{2,1}) \cong \pi_{a,b}(S^{3,2})$ for $a-b\ge 2$) | `between`: the two targets |
| `exponent` | what kills the torsion of the region (§2.4.1) | `exponent` |
| `direct_sum` | each group is the sum of others (§2.4.2) | `summands` |
| `base_change` | the values over one base are those over another (§13.29) | `from_base` |

A rule may carry a `localization` (§13.11). A range in which stabilization is an isomorphism is not a rule but a map rule: for
$\Sigma_{\mathbb{P}^1}$ the rules `abh_p1_freudenthal_iso` and `abh_p1_freudenthal_edge` on the map `stab_motivic` (Asok–Bachmann–Hopkins; the reading is
logged in `docs/VERIFICATION.md`).

**Which value a cell shows.** A cell is (atlas, target, source, base, level). All candidates for it are ranked
(`candidates.rank_on`), by these questions in this order:

1. integral, before localized, before completed at $\ell$ and $\eta$;
2. a whole value, before one with an unknown part, before a bare "?";
3. origin: entry or table cell, family, isomorphism rule, direct-sum rule, transport along a map, vanishing rule;
4. any other status, before `announced`;
5. the more specific base.

The first is shown, the others stay listed in the drawer ("All values here"). A bare "?" ranks last, whatever its origin: a bound does
not hide a group derived elsewhere, and stays shown beside the value (Konrad, 2026-12-06).

**Contradictions.** Two explicit values on one cell, level, base and localization are an error unless one `supersedes` the other or
exactly one is announced (E060), or one is an order we conclude that narrows the range of the other (§2.3.2). Errors too: an explicit value or a family against a vanishing rule (E061) or against a family on whether
the group is zero (E062). An explicit value that differs from a family's is W063, cells joined by a proved isomorphism that differ are W065,
values that cannot be compared W066. A bound stays beside a value and contradicts it only where a check says so (E094, E104).

#### 2.4.1 Exponent rules

A rule of `kind: exponent` bounds the exponent of the groups in a region without giving them: for every prime $p$ it names, $p^e$
annihilates the $p$-primary torsion of every group in the region (Selick: $p$ kills the $p$-primary part of $\pi_k(S^3)$, $k>3$, $p$ odd;
Cohen–Moore–Neisendorfer: $p^n$ for $S^{2n+1}$; James: $4^n$ at 2).

```yaml
- id: selick_odd_exponent_s3
  atlas: classical_unstable
  kind: exponent
  where: n == 3 and i > 3
  exponent: {prime: odd, power: 1}    # prime: a prime, `odd` or `all`; power: an integer or an expression in the
  …                                   #   coordinates, e.g. '(n - 1) // 2' for S^{2m+1}
```

- The rule gives no value and no candidate. Its cells carry the bound as a constraint: the drawer shows it ("3¹ kills the 3-primary
  part") over the bases the rule applies to; the rule page says how many cells of the window lie in its region.
- **E069**: an entry, table cell or family value in the region, on a base the rule applies to, with a summand $\mathbb{Z}/p^f$, $f>e$.
  Free summands have no $p$-torsion; opaque summands are not counted. A value completed at $q$ is checked at $q$ only, a rule completed
  at $q$ speaks of $q$ only; a value or rule with the characteristic inverted is not checked.
- **E050**: `exponent` missing or on another kind, a power that does not compile or is negative in the region, a `prime` that is not one.
  **W052**: no cell in the window.
- **Unnamed bound.** Some sources prove the groups of a region torsion with a bound they do not name (Ananyevskiy–Elmanto–Röndigs–Yakerson:
  one $N(m,w)$, the same for every field, kills $\pi_{s,w}(\mathbb{1})[1/e]$ for $m,w\geq1$). Such a rule writes
  `exponent: {bound: unnamed, depends_on: [m, w]}`: no `power`, no single prime (`prime` absent or `all`); `depends_on` names coordinates of
  the atlas kind (else E050). The drawer says "some N, depending only on m, w (the same for every base), kills the group".
  **E056**: a value in the region, on a base the rule applies to, with a free, $\mathbb{Z}_p$, ℓ-adic or $\mathbb{Q}$ summand. Opaque summands are not
  checked. Unlike $p^e$, the check runs whatever the localizations: completing, rationalizing or inverting a prime keeps a torsion
  group torsion (or makes it 0), and $\mathbb{Z}[1/e]$ is still not torsion.
- **Lean**: `∀ x : G, (∃ m : ℕ, p ^ m • x = 0) → p ^ e • x = 0`, under `∀ p : ℕ, p.Prime → p ≠ 2 →` for `odd` (without `p ≠ 2` for `all`),
  quantified over the region like a vanishing rule. An unnamed bound over a family of bases is
  `∃ N : ℕ, 0 < N ∧ ∀ (k : Type*) [Field k] …, N • 𝟙 F = 0` for the sheaf `F` of the cell, with the indices outside: the base is quantified after
  the number. Over one fixed base it has no statement (category `exponent`).

#### 2.4.2 Direct-sum rules

A rule of `kind: direct_sum` says that each cell of its region is the direct sum of other cells (Mimura–Toda, Theorem 6.5: the Hopf
fibrations give $\pi_i(S^n)\cong\pi_{i-1}(S^{n-1})\oplus\pi_i(S^{2n-1})$ for $n=4,8$).

```yaml
- id: hopf_splitting_s4_s8
  atlas: classical_unstable
  kind: direct_sum
  where: (n == 4 or n == 8) and i >= 1
  summands:                                       # one or more cells; each index an integer or an expression
    - {target: {n: n - 1}, source: {i: i - 1}}    #   in the coordinates of the summed cell
    - {target: {n: 2*n - 1}, source: {i: i}}      # `atlas: <id>` names another atlas (§13.57)
  …
```

- **Values.** Over each base the rule applies to, a cell of the region without a value (a merely rationalized one counts as none) gets the
  sum of its summands' values at the level of sections, origin `rule_sum`, status and verification the weakest of the rule and the summands.
  Every summand must lie in the window and hold a concrete value there: no `?`, no opaque summand, no free text. The values come from entries,
  tables, families, isomorphism and vanishing rules, never from transported or other derived values: one pass. Zero summands drop out.
  Localized summands must share one localization; integral ones are brought to it (§13.11), and the sum is localized. Over the base `C2` a summand
  in a classical atlas is read over `integral`. No summand is inferred by cancellation, although for finitely generated groups that would be valid.
- **Checks.** A cell of the region that holds a value is compared with the sum: **W065** where they differ, **W066** where they cannot be compared.
  **E050** for `summands` missing or on another kind, a summand without the kind's indices, an expression that does not compile; **W052** for a
  region without a cell in the window.
- **Display.** The rule page shows the isomorphism over the index names and how many cells it fills; the drawer names the origin "direct-sum rule"
  and the summed cells.
- **Lean**: `Nonempty (G ≃+ G₁ × G₂)` over the region, with `Additive` of mathlib's homotopy groups. A summand with index $i-1$ takes
  `[NeZero (i-1)]`, so the cell $i=1$ (a sum with $\pi_0$) drops out.
- The case $n=2$ ($\pi_i(S^3)\cong\pi_i(S^2)$, $i\geq3$) is not a sum of two cells and is not entered this way.

### 2.5 Maps between atlases, and implications

Realizations, stabilization and the other comparisons are entries of `vocabularies.maps`, each from one atlas to another (or to itself). An
item never types the image of a cell: `kinds.transform` computes it from the map's `kind`. For the spheres:

| map kind | needs of the base (`requires_property`) | $S^{p,q}\mapsto$ | $\pi_{a,b}(S^{p,q}) \to$ |
|---|---|---|---|
| `complex_betti` | complex embedding | $S^p$ | $\pi_a(S^p)$ (stem $k$) |
| `real_betti` | real embedding | $S^{p-q}$ | $\pi_{a-b}(S^{p-q})$ (stem $m$) |
| `c2_betti` | real embedding | $S^{(p-q)+q\sigma}$ | $\pi^{C_2}_{(a-b)+b\sigma}(S^{(p-q)+q\sigma})$ |
| `etale` | separably closed | $\ell$-complete $S^p$ | $\pi_a$ of it; Galois action and weights are not modelled |
| `stabilization` | none | $\Sigma^\infty_{\mathbb{P}^1}$ | $\pi_{k,t}(\mathbb{1})$; likewise in the classical and $C_2$ atlases |

The other kinds: `underlying` and `fixed_points` ($C_2$ to classical), `completion` (classical to étale), `eta_periodization` (§13.16), and for the
groups `evaluation`, `inclusion`, `covering`, `j_homomorphism`, `stable_j_homomorphism` (§13.34 to §13.37, §13.54 to §13.57). A pair of atlas kinds
without a transform is an error (E026), a map at a base that does not have the property too (E080).

What is known about the induced map is recorded where it is proved: on one cell as an implication of an entry (§2.2), on a region as a map
rule (§13.5, §13.12, §13.19). Values travel along proved isomorphisms (§13.5).

### 2.6 References

Required: `id`, `type` (article, book, preprint, thesis, incollection, misc), `authors`, `title`, `year`. Optional: `venue`, `volume`, `pages`, `arxiv`,
`doi`, `mr`, `url`; `contains`, `notation`, `read`, `note` (what the reference says of itself, §13.49); `proofs_unchecked` (§13.42);
`not_seen: {wanted, searched}` for a source nobody here has seen (§13.10; E091: it may be cited only second hand). Every proved or announced item
needs a citation with a locator, a theorem or page number (E041). `/refs/` lists the references with what cites them and offers BibTeX.

---

## 3. Validation (`scripts/validate_atlas.py`)

### 3.1 Checks

The codes and their exact meaning are in `scripts/atlas/findings.py`, the checks in `scripts/atlas/checks*.py`. E is an error, W a warning.

1. **Schema** (JSON Schema, Draft 2020-12): required keys, vocabularies of values, id patterns, no unknown keys (E001). A file that is not YAML is
   E002. After either nothing else is checked.
2. **References between items**: bases, requirements, techniques, categories, references, maps, sheaves, atlases and items resolve (E010 to E018, E023,
   E024). Ids are unique among all items together, and within each vocabulary, the references, the atlases and the efforts (E020). `conditional_on` with
   `derived_from`, and `specializes`, have no cycle (E021, E022).
3. **Indices**: the names fit the atlas kind (E025), the values are in its range (E030), `group_kind` fits $a-b$ (E031), an explicit cell lies in the
   `display` window (E032), the level exists in the atlas (E033). E030 and E032 do not apply to an entry of the unstable motivic or $C_2$ atlas
   with `regime: stable`.
4. **Status and evidence**: E040, E041, E042, E044, E045 (§2.2, §2.2.1; E044: an open entry may not claim an isomorphism); citation roles and second-hand citations E088,
   E089, E091 (§13.10); an item conditional on an effort that is not yet complete stays `unverified` (E093, §13.27).
5. **Short texts written from sources** (E046), so that no source's text is reproduced: a technique's `summary` has at most 90 words, its `example` 120,
   a note 160, a problem's statement 160; each at most two quotations of at most 15 words, and a locator on every citation. An erratum quotes at most 15
   words at a time; E048 checks its sides and its resolution (§13.14).
6. **Expressions and symbols**: E050, E053.
7. **Cells against each other** (§2.4): E060, E061, E062, E064, W043, W052, W063, W065 to W068, E069, E056, E094, E104; localized values E034 to E038, W039, E047, W049, W068
   (§13.11, §13.20, §13.29, §13.41).
8. **Maps, base rules, sequences, elements, tables**: E080, E081, E083 to E085, W086 (§13.12, §13.19), E095 (§13.29), E096, E097 (§13.33),
   E098 to E102 (§13.39), E103 (§13.38), E105 (§13.59).
9. **The rest**: Lean fields of entries E070 to E072; an effort or formalization target that names no atlas item E090; the history of a problem out of order
   W087; mathematics outside `$…$` in a title W092.

Values are compared as terms (§15.2). Where a reference does not resolve or an expression does not compile, the checks that need the expanded cells
do not run; E071 needs data without errors.

Outside the validator: every formula must render under KaTeX with `strict: "error"` and the shared macros (the site build), and the file must be formatted
(`fmt_atlas.py --check`).

### 3.2 CLI contract

```
uv run python scripts/validate_atlas.py data/atlas.yaml schema/atlas.schema.json [--format text|json|github] [--strict]
```

Exit 0 on pass, 1 on errors, 2 on usage errors; warnings fail only with `--strict`. Each finding carries a stable code, the **line number**, the id and
the field path, sorted by line and code:
`data/atlas.yaml:212: E014 entries[pi_3_2_of_s_2_1].citations[0].ref: unknown reference 'Morel2021'`.
`--format github` prints `::error file=…,line=…::` annotations for CI.

### 3.3 Tests

A minimal valid fixture and one mutation of it per finding code (`tests/test_codes.py`; a test fails if a code has no mutation), the formatter's
idempotence, family expansion and cell resolution on the real atlas, CLI exit codes, and the property tests of §15.4.

---

## 4. Browser bundle (`scripts/build_browser_data.py`)

Validates first and refuses an atlas with errors, with `--strict` also one with warnings. It writes to `build/`:

- `atlas-bundle.json`, which the site build reads: references, vocabularies, the expanded cells with every candidate and its `origin`, the links along
  maps with computed targets, counts, and the dataset version (release, commit, date, `schema_version`, `conventions_version`);
- `atlas.json`, `data/cells.json`, `data/<atlas-path>-cells.json`, `data/<page path>.json`: what the site publishes as data (§13.26);
- `lean.json`: the statements and their state (§5.5). "Proved in Lean" comes from the list `lean/proved.txt`; an audit given with `--lean-audit` is
  only compared with it.

The output is deterministic (sorted keys, stable order) apart from the build stamp, so two builds can be compared.

**Windows.** The build widens the last column of an atlas's window if it is full, so that the edge of the known stays visible (§11a).

---

## 5. Lean 4 track

### 5.1 What it is, honestly

The Lean track is a **typed registry of statements** that stays in sync with the YAML. Every item of the atlas that can be stated has a Lean
statement on defined notions; most proofs are `sorry`. Which are proved is in `lean/proved.txt`, the counts are in `STATUS.md`, the files in
`lean/README.md`. The end goal is the whole atlas checked by Lean; the first goal (Konrad, 2026-12-07) is every statement of the atlas
stated in Lean, on notions that are themselves formalized.

Since 2026-12-16 no notion of a statement is an axiom of our own: each is a definition, from mathlib, from TauCeti, or built here. The audit
(§5.3) would find one, and an item is not `proved` while its statement or proof uses one.

**A definition is not a comparison.** Neither mathlib nor TauCeti has $\mathbb{A}^1$-homotopy theory, Milnor–Witt K-theory or hermitian K-theory
of schemes. What is built here for them is defined and type-checked, but in most cases nobody has proved in Lean that it is the object of the
literature. This section says for each notion which definition stands, in which file, what is proved about it, and what is **not proved**.
A statement of the atlas means what its definitions mean, no more. The file headers have the constructions and the sources; the open work is in
`research/lean-plan.md` §3. The items whose statement says less than their text are listed in `research/lean-weaker-statements.md`.

The notions are gathered, one file per area, in `lean/AtlasOfSpheres/Interface/`; a generated file imports only the interface of its atlas. A name
of the interface often only wraps a construction; the file given below is the one with the construction. The theory is in `lean/AtlasOfSpheres/Theory/`, general lemmas in `ForMathlib/` and `ForTauCeti/`. Paths below are relative to `lean/AtlasOfSpheres/`; a file named
without a folder is in the folder last named.

#### 5.1.1 Classical and étale groups

- **Groups and stems** (`TauCeti.lean`). `SpherePi n i` is mathlib's homotopy group $\pi_i$ of the unit sphere $S^n$ (`Sphere n`), based at TauCeti's north pole, so
  that TauCeti's suspension applies. `StableStem k` is TauCeti's stable stem for $k\geq0$ and the same kind of colimit for $k<0$; that it is $0$ there is a
  theorem (`stableStem_subsingleton_of_neg`), not a convention.
- **Stabilization**: `stabClassical n i k` is the inclusion into the colimit, for $n=1$ or $i=1$ after one suspension, and $0$ where it is not that
  map ($k\neq i-n$, or $n=0$).
- **Proved**: the vanishing below the diagonal, $\pi_n(S^n)$, the circle, $\pi_3(S^2)$, Freudenthal's theorem (`Theory/Classical/Freudenthal.lean`, one step
  further for even spheres in `FreudenthalEven.lean`), the splittings of $\pi_i(S^4)$ and $\pi_i(S^8)$ (`HopfSplitting.lean`) and the first
  two stems (`FirstStem.lean`, `SecondStemValue.lean`).
- **$\theta_6$** (`classical_stable_pi_126_theta6`, by `lean.statement`): the statement is
  `∃ x : StableStem 126, ¬ StableStem.AdamsFiltrationAtLeast 2 3 x`, some element does not have mod 2 Adams filtration at least 3
  (`Theory/Classical/AdamsFiltration.lean`, by factorization through maps that are zero on mod $p$ homology). That this is the survival of $h_6^2$ is an
  argument in words in that file, not checked by Lean; the framed manifolds and the Kervaire invariant are not in the statement.
- **Étale**: `EtalePi ℓ n i` (`Interface/Classical.lean`) is $\pi_i$ of the realization of the Bousfield–Kan completion of $\operatorname{Sing}S^n$ at
  $\mathbb{Z}/\ell$ (LNM 304, Ch. I, 2.1, 3.3, 4.1, 4.2; `Theory/Simplicial/BousfieldKan.lean`), and `etaleCompletion` the map to it.
  **Not proved**: that the completion is a Kan complex; the cosimplicial identities of the resolution (the total space is defined by cofaces and
  codegeneracies and does not use them); that its groups are $\pi_i\otimes\mathbb{Z}_\ell$ (the map rule `bousfield_kan_completion` states it); any link to the étale
  homotopy type of schemes.

- **Classical spectra** (`Theory/Stable/Classical/ClassicalSpectrum.lean`): sequential spectra of based spaces for TauCeti's reduced suspension, their homotopy groups for every integer, and `ClassicalSpectrum.SH`, the localization
  at the maps that are isomorphisms on all of them. **Proved**: the homotopy groups of the sphere spectrum are the stable stems (`stemToSphere_bijective`).
- **ko and ku** (`ConnectiveK.lean`): the $n$-th space is the space of star homomorphisms from $C(S^n,\mathbb{R})$ to the $n\times n$ matrices over $\mathbb{R}$ or $\mathbb{C}$, that is, of $n$ dimensions split into orthogonal lines with labels in $S^n$ (after Segal). The unit
  maps and complexification are explicit. **Not proved**: that these are the connective covers of $KO$ and $KU$; any homotopy group.
- **The $K(1)$-local sphere** (`KOneLocal.lean`): `KOneLocalSphere p` is the type of the reflections of the sphere, in `ClassicalSpectrum.SH`, to the objects that receive only the zero map from every $KU/p$-acyclic object. An object is acyclic if it has only the zero map to
  $KU/p\vee\Sigma KU/p$, a spectrum made of unitary groups, their loops, an explicit Bott map and a Moore space. A statement is about every such reflection. **Proved**: homotopy groups and unit map do not depend on the reflection. **Not proved**: that one exists
  (Bousfield); Bott periodicity; that acyclic for cohomology and for homology in $KU/p$ is the same.

#### 5.1.2 $C_2$-equivariant groups

All files are in `Theory/Equivariant/`. $C_2$ is `ℤˣ`; the representation sphere $S^{m+n\sigma}$ is `RepSphere m n`, a unit sphere with $-1$ acting on $n$ coordinates.

- **Unstable** (`Equivariant.lean`): `C2Pi p q a b` $=\pi_{a-b}(\operatorname{Map}_*(S^{b\sigma},S^{(p-q)+q\sigma})^{C_2})=\pi^{C_2}_{a,b}(S^{p,q})$, mathlib's homotopy
  group of the subspace of based equivariant maps (`BasedEquivariantMaps`, `EquivariantHomotopyGroup`, for any group). It is a group for $a-b\geq1$ and only a
  pointed set for $a=b$. **Proved**: it is the set of based $C_2$-homotopy classes $[S^{a,b},S^{p,q}]^{C_2}_*$ (`c2PiEquivClasses`,
  `EquivariantHomotopy.lean`), with the pinch sum as group law (`c2PiEquivClasses_symm_mul`); the smash products of representation spheres are
  representation spheres (`RepSphere.smashHomeomorph`, `RepSphereSmash.lean`).
- **Maps**: the fixed points `c2FixedPoints`; the underlying map `c2Underlying`, whose sign is fixed by the chosen identification of
  $I^a/\partial I^a$ with $S^{a,b}$ and which no map rule uses; the trivial and the sign suspension `c2Suspension`, `c2SignSuspension` (`EquivariantSuspension.lean`).
- **Stable** (`EquivariantStable.lean`): `C2StablePi s w` $=\operatorname{colim}_n\pi^{C_2}_{A+2n,B+n}(S^{P+2n,Q+n})$ along the suspension by the regular
  representation, for all integers $s=A-P$, $w=B-Q$, with $A-B\geq2$, so that every term is abelian. The indexing is Dugger–Isaksen's (their §1.2), the one of the
  `c2_stable` tables. The start (`c2StableStart`) lies at a multiple of $\rho$, the sphere at which the motivic sequence starts, so that realization sends terms to terms.
  `c2Stab` is the stabilization, a function because its source may be only a pointed set; the order of the suspension coordinates in it is a convention, which
  bijectivity and surjectivity do not see.
- **Fixed points of the stems** (`EquivariantFixedPoints.lean`): `c2StableFixedPoints s w : C2StablePi s w →+ StableStem (s - w)`. **Proved**, because the definition
  needs it: the sign suspension does not change the fixed points (`c2FixedPoints_c2SignSuspension`), and the trivial suspension goes to the suspension
  (`c2FixedPoints_c2Suspension`).
- **Proved** besides: the equivariant suspension theorem (`EquivariantFreudenthal.lean`), vanishing rules and first values (`EquivariantRange.lean` and the files
  `STATUS.md` names).
- **Not proved**: that the colimit does not depend on its start; that `c2Stab` does not depend on the term it goes through and is a homomorphism for $a>b$; that `c2StableFixedPoints` commutes with `c2Stab` and `c2FixedPoints`, and that it
  is the map of the geometric fixed points of spectra; the splittings (`fixed_points_split`, `fixed_points_onto_2w`, `fixed_points_split_2w` are stated only); an underlying
  map on the stable stems.
- **A second model**: `Theory/Stable/C2/` has $C_2$-spaces as presheaves on the orbit category, spectra, `C2Spectrum.SH` and the completed stems
  `C2CompletedStablePi`. That it agrees with `C2Pi` and `C2StablePi` is a remark there, not a theorem; that the completions exist is not proved. No statement uses it.

#### 5.1.3 Groups acting on spheres, exceptional and split groups

- **Compact classical groups** (`Theory/Groups/`): `SUPi`, `SOPi`, `CompactSpPi` are mathlib's homotopy groups of matrix groups (`ClassicalGroups.lean`);
  `SUStablePi`, `SOStablePi`, `SpStablePi` the colimits along the block embeddings (`ClassicalStableGroups.lean`). **Not proved**: that these are the homotopy groups of the union.
  The evaluations on spheres are `evalSO`, `evalSU`, `evalSp` (`ClassicalGroupsEval.lean`).
- **J**: `jHom` (`JHomomorphism.lean`), whose sign may depend on the choices made. The stable $J$ exists in Lean too (`stableJ`, `JStableHom.lean`), but the generator does
  not use it yet; the rules on the image of $J$ rest on Adams' theorem, a named hypothesis (`AdamsImageOfJ`, `JStable.lean`), neither proved nor assumed.
- **Exceptional groups** (`ExceptionalGroups.lean`): `G2`, `F4`, `E6`, `E7`, `E8` are automorphism groups after Yokota (arXiv 0902.0431v1), `G2Pi` to `E8Pi` their homotopy
  groups. **Proved**: they are topological groups, the Jacobi identity of $\mathfrak{e}_8$ (`e8Bracket_jacobi`, `ExceptionalJacobi.lean`), the stabilizer $\operatorname{SU}(3)$ in $G_2$ and
  low homotopy groups of $G_2$ and $F_4$ (`G2LowHomotopy.lean`, `G2PiFive.lean`, `F4LowHomotopy.lean`). **Not proved**: that they are the compact, simply connected Lie groups of these types. Some facts behind the definitions are only checked numerically (`lean/numerics/yokota_check.py`).
- **With an involution** (`Theory/Equivariant/`): `C2SUPi`, `C2SpPi` (`EquivariantGroups.lean`), `C2SpinPi` (`EquivariantSpin.lean`) and `C2ExcPi n` for the exceptional group of rank $n$
  (`EquivariantExceptional.lean`). On $\operatorname{Spin}(n)$ the involution comes from the change of sign of every second coordinate of $\mathbb{R}^n$; on $G_2$ to $E_8$ it is the conjugation by the antilinear map of the
  complex octonions whose fixed points are the split octonions. **Proved**: this map respects the products and forms that define the groups. **Not proved**: that these $C_2$-spaces are the complex points of the
  split groups up to equivariant homotopy, and what the fixed groups of $\operatorname{Spin}(n)$ and of $G_2$ to $E_8$ are; the dimensions of the last five are checked numerically, for $E_8$ from the number for $E_7$ and a trace computed by hand (`lean/numerics/split_involutions.py`).
  The maps out of $\operatorname{SU}(n)$ and $\operatorname{Sp}(n)$ are in `EquivariantGroupsMaps.lean`. The stable groups are colimits (`EquivariantGroupsStable.lean`): `C2SUStablePi`, `C2SpStablePi`, `C2SpinStablePi` of sets, for all $a\geq b$, with
  the maps `stabC2SU`, `stabC2Sp`, `stabC2Spin` into them, and `C2SpinStableGroup` of groups, for $a>b$. The exceptional isomorphisms onto $\operatorname{Spin}(3)$, $\operatorname{Spin}(5)$ and $\operatorname{Spin}(6)$ are not constructed: a statement says that an
  isomorphism of topological groups with involution (`C2GroupIso`) exists.
- **The stable row alone**: an item whose region says `n >= 1000` is about $n=\infty$ (§13.36). It is stated on the stable group, without a variable $n$.
- **Split groups** (`Interface/MotivicGroups.lean`): `MotSL`, `MotSp` (indexed by the size $n$ of the matrices, $n$ even), `MotSpin`, `MotG2`, `MotF4`, `MotE6`, `MotE7`, `MotE8` are the pointed motivic spaces of a functor from rings
  to groups (`grpSpace`). **Not proved**: that the functors are represented by smooth affine group schemes, and that `splitSpin` (`Theory/Motivic/MotivicSpin.lean`) is the simply connected Chevalley
  group. The stable groups $\operatorname{SL}$, $\operatorname{Sp}$ and $\operatorname{Spin}$ are the unions of the $\operatorname{SL}_n$, $\operatorname{Sp}_{2n}$ (`MotivicStableGroups.lean`) and $\operatorname{Spin}_{2n+1}$ (`MotivicSpinStable.lean`). $F_4$, $E_6$, $E_7$, $E_8$ are the points of TauCeti's simply connected Chevalley group schemes
  over $\mathbb{Z}$ (`Theory/Motivic/MotivicExceptional.lean`); `MotExceptional k n` is the group of rank $n$, for statements in which the rank is a variable, and then the statement says that $n$ is one of $2,4,6,7,8$.
  **Not proved**: that these schemes are smooth, and that their type $G_2$ is `MotG2`.
- **Maps out of the split groups** (`Interface/MotivicGroups.lean`), on the sections over the base field: `stabMotSL`, `stabMotSp`, `stabMotSpin` into the stable groups; `motSLInSpin`, `motSpInSpin`, `motG2InSpin` into
  $\operatorname{Spin}_3$ to $\operatorname{Spin}_7$; `evalMotSL`, `evalMotSp` (the first column, onto $\mathbb{A}^n\smallsetminus0$) and `spinEval` (onto the quadric $q=1$). $\mathbb{A}^n\smallsetminus0$ and the quadric are not our model of $S^{p,q}$: a statement says that
  an identification (`PiZigzag`, two maps that are isomorphisms on all homotopy sheaves) exists, and what the evaluation does after it. **Proved**: $\operatorname{SL}_2\cong\operatorname{Spin}_3$, $\operatorname{Sp}_4\cong\operatorname{Spin}_5$, $\operatorname{SL}_4\cong\operatorname{Spin}_6$ over every ring.
- **`KQSheaf k n`**, the stable values of $\operatorname{SL}_n$: for $n\geq1$ the sheaf of Quillen K-theory of based free modules (`quillenKSheaf`, `Theory/KTheory/KTheorySheaf.lean`), $\mathbb{Z}$ for
  $n=0$ and $0$ for $n<0$ by definition. That these are the sheaves of $K_0$ and of negative K-theory is not proved.
- **`KIndSheaf k n`**, $\mathbf{K}^{\mathrm{ind}}_n$, the cokernel of $\mathbf{K}^M_n\to\mathbf{K}^Q_n$: for $n\geq1$ the sheaf of $K_n$ modulo the subgroup generated by the products $\{a_1,\dots,a_n\}$ of units
  (`kIndSheaf`, `Theory/KTheory/UnitSymbols.lean`), and $0$ for $n\leq0$. A cokernel depends only on the image, so the definition needs the symbols but not the map from Milnor K-theory. The product with a unit $a$ comes from the
  automorphism $a$ of the identity functor, which gives a homotopy from the identity of $BQ$ to itself (`SelfHomotopy.lean`). **Proved**: the symbols are natural in the ring, the product with $a$ is additive on $K_n$, $n\geq1$, and $0$ for $a=1$.
  **Not proved**: that the product is the one of the ring $K_*$, up to sign; that it is additive on $K_0$ and multiplicative in $a$, and the Steinberg relation, so that Milnor K-theory maps onto the subgroup;
  and that Morel's sheaf $\mathbf{K}^M_n$ has the same image, for which its stalks have to be generated by symbols (Kerz, also for finite residue fields).
- **`HSheaf k s w`**, **`HModSheaf k ℓ s w`** and **`MotivicCohomologyGroup k s w`** (`Interface/MotivicCohomology.lean`): the sheaves $\mathbf{H}^{s,w}$ of motivic cohomology with coefficients $\mathbb{Z}$ and $\mathbb{Z}/\ell$, and the group
  $H^{s,w}(k)$, by **Grayson's complexes** (`Theory/Motivic/GraysonComplex.lean`): $\mathbb{Z}(w)$ in degree $w-p$ is the group of the finitely generated projective $R[\Delta^p]$-modules with $w$ commuting automorphisms, with the direct sum
  as sum, modulo those with some automorphism $1$; $\mathbb{Z}/\ell$ by the cone of $\ell$. The sources mean Suslin–Voevodsky's complexes of finite correspondences. **Not proved, and not assumed in Lean**: Suslin's theorem (2003, Theorem 6.1) that the two are
  quasi-isomorphic as complexes of Nisnevich sheaves on the smooth separated schemes of finite type, over any field and in every weight, through which every statement with these sheaves means its entry; $\mathbf{H}^{0,0}=\mathbb{Z}$, $\mathbf{H}^{1,1}=\mathbb{G}_m$, $\mathbf{H}^{w,w}=\mathbf{K}^M_w$. **Proved**: $\mathbf{H}^{s,w}=0$ for $s>w$, and the
  homotopy that makes $a\mapsto[R;a]$ additive. Why not the sources' definition: `research/motivic-cohomology-sheaves.md`.

#### 5.1.4 Nisnevich sheaves and motivic spaces

All files are in `Theory/Motivic/`.

- **Sheaves** (`SmoothNisnevich.lean`): `AbSheaf k` is the category of sheaves of abelian groups on mathlib's category of smooth schemes over $\operatorname{Spec}k$, for a commutative ring $k$
  (so $\mathbb{Z}$ and $\mathbb{Z}_{(p)}$ are covered), with TauCeti's Nisnevich topology; `AbSheafOn S` is the same over any scheme. On it: `AbSheaf.Iso`, `AbSheaf.sections` (over $\operatorname{Spec}k$),
  `AbSheaf.sum`, `AbSheaf.modN` (the cokernel of $n$), `AbSheaf.const`, `AbSheaf.IsExtension`, `ZSheaf`, `ZeroSheaf`. `GmSheaf k` is TauCeti's sheaf of units (`GmSheaf.lean`).
- **Spaces** (`MotivicSpace.lean`): `MotSpace k` are the pointed simplicial presheaves on the smooth separated $k$-schemes of finite type (`SmFtSite.lean`, proved essentially small, which the small object argument needs).
  Morel–Voevodsky use simplicial sheaves; that this gives the same homotopy theory is the literature's. The schemes are separated because realization needs Hausdorff spaces of complex
  points (Konrad, 2026-12-15).
- **Spheres**: `MotSphere k p q` $=(S^1)^{\wedge(p-q)}\wedge\mathbb{G}_m^{\wedge q}$, pulled back from $\operatorname{Spec}\mathbb{Z}$ by construction. The circle is $\Delta[1]/\partial\Delta[1]$ in the universe of the base
  (Konrad, 2026-12-10), so that the structure maps of the sphere spectrum are associativity isomorphisms.
- **Fibrant replacement** (`MotivicFibrant.lean`): `SPsh.fibrantReplacement`, by the small object argument on a set `motivicJ` of maps. Its injective objects are meant to be the motivically
  fibrant presheaves (Hirschhorn 3.4.1, 4.2.1, 4.2.4, applied to the localized projective structure of Dugger–Hollander–Isaksen and Blander). `motivicJ` is not claimed to generate the trivial cofibrations. It holds, besides the
  generating maps, their translates by powers of $\mathbb{G}_m$: then $Y(\mathbb{G}_m\times-)$ is fibrant when $Y$ is, by an adjunction alone (`SPsh.IsMotivicFibrant.gmShift`). The frame is shared with the
  $C_2$-spaces (`Theory/Presheaf/SPshFrame.lean`, decision 37 of `research/lean-plan.md`).
- **Proved**: a fibrant presheaf is objectwise a Kan complex (`SPsh.IsMotivicFibrant.kanComplex`); fibrant loop objects exist (`MotivicLoops.lean`).
- **Not proved**: the model structure, and that this is its fibrant replacement; that the translates, and the generating maps over all of the site instead of representatives, give the same injective objects;
  that schemes of finite type and all smooth schemes have the same sheaves, or separated and non-separated ones the same homotopy sheaves.

#### 5.1.5 Unstable motivic homotopy sheaves

$\pi_{a,b}(X)$ has the structure its degree $a-b$ gives it, so it has three names (`Interface/Motivic.lean`):

| Name | Degrees | Kind | Definition |
|---|---|---|---|
| `UnstablePi` | $a\geq b+2$ | `AbSheaf` | the sheaf of the abelianizations of the groups below; the groups are commutative already (proved, `isCommPresheaf_motivicPiPresheaf`, `EtaMotivic.lean`) |
| `UnstablePiGrp` | $a\geq b+1$ | `GrpSheaf` | $\pi_{a-b}$ of the values of the fibrant replacement, $\mathbb{G}_m$-loops $b$ times as kernels of the restriction along the unit section, sheafified (`Theory/Motivic/MotivicHomotopy.lean`) |
| `UnstablePiSet` | $a\geq b$ | `SetSheaf` | $\pi_{a-b}$ of the derived $\mathbb{G}_m$-loops (homotopy fibres), sheafified (`MotivicHomotopySet.lean`); the base point is forgotten |

The kernel formula is wrong for $\pi_0$ (away from the base component the map on $\pi_1$ need not be surjective), hence the other construction for sets. For $a\geq b+1$ the two agree
(`unstablePiGrp_toSet_iso`, proved). Each name takes its degree condition as an argument that `omega` proves from the hypotheses, so a statement at the wrong level does not elaborate.

- **Proved**: the presheaves of groups of a point are trivial and its abelian sheaf is zero (`MotivicPoint.lean`; not $a=b$, nor the sheaves of groups and sets); the homotopy sheaves of $\mathbb{G}_m$
  (`Theory/MilnorWitt/MotivicGmValues.lean`).
- **Not proved**: that this is Morel's sheaf of $[S^{a-b}\wedge\mathbb{G}_m^{\wedge b}\wedge V_+,X]$. That rests on the fibrant replacement being the one of the literature (noetherian base of finite Krull
  dimension), on the split cofibre sequence $V_+\to(\mathbb{G}_m\times V)_+\to\mathbb{G}_m\wedge V_+$ behind the kernel formula, and on the comparison of the sites. Nor is the abelian level compared with the set level.
- **Stabilization**: `motivicStab` ($a\geq b+2$, a homomorphism) and `motivicStabSet` ($a\geq b$, a function), on the sections over $\operatorname{Spec}k$ (`MotivicStabilization.lean`,
  `MotivicStabilizationSet.lean`). They suspend first by $S^1$, then by $\mathbb{G}_m$, to a sphere $S^{2M,M}$. **Not proved**: that the result does not depend on $M$ or on the order of the suspensions; that in degree $0$ it agrees with the
  suspension of the groups one degree up. There is no homomorphism out of the level $a=b+1$ as such.
- **`FA1Gm k`**, the symbol $\mathbf{F}^{\mathbb{A}^1}(1)$, is a structure and not a sheaf: a strongly $\mathbb{A}^1$-invariant sheaf of groups (Morel's Definition 7) with a pointed map from $\mathbb{G}_m$ through which every such map factors
  uniquely (`StronglyA1Invariant.lean`). See §5.7 for what a statement with it says. **`FA1GmSmash k n`** is the same on the sheaf of sets $\mathbb{G}_m^{\wedge n}$ (`GmSmashFree.lean`); it stands for Du's $\mathbf{P}_n$.

#### 5.1.6 Stable motivic homotopy, η, completions and covers

- **Stable sheaf**: `StablePi k s w` is the colimit of $\pi_{s+2n,w+n}(S^{2n,n})$ along the $\mathbb{P}^1$-suspension, from a start where every term is abelian (`Theory/Motivic/MotivicStable.lean`). **Proved**: the suspension map is the
  one that $RE\to\Omega^{2,1}RE'$ induces, followed by $\pi_{a,b}(\Omega^{2,1}Z)\cong\pi_{a+2,b+1}(Z)$ (`MotSpaceFtOn.motivicSuspension_eq_comp_loopsP1PiIso`), and does not depend on the chosen extension
  (`MotivicLiftUnique.lean`). Reading it as the suspension of the literature rests on what §5.1.5 rests on.
- **$\operatorname{SH}(S)$** (`Theory/Stable/Motivic/MotivicSpectrum.lean`): `MotSpectrumOn.SH` is the localization of the $S^1\wedge\mathbb{G}_m$-spectra at the maps that induce isomorphisms of all $\pi_{s,w}$ (Konrad, 2026-12-11). **Proved**: `StablePi`
  is the homotopy sheaf of its sphere (`SH.stablePi_sphere`), and exactly the $\pi_{*,*}$-isomorphisms become isomorphisms (`isIso_toSH_map_iff`). **Not proved**: that this is the $\operatorname{SH}(S)$ of the literature, which rests on the
  stable equivalences of $\mathbb{P}^1$-spectra being the $\pi_{*,*}$-isomorphisms (Jardine, *Motivic symmetric spectra*; not checked at a locator); small hom-sets; the triangulated and monoidal structure;
  $\pi_{s,w}(E)=[\Sigma^{s,w}\mathbb{1},E]$; that the colimit does not depend on its start.
- **η**: `EtaPeriodicPi k m` is the colimit along the suspension followed by $\eta$, where $\eta$ is $x\mapsto\mu^*x-p_1^*x-p_2^*x$ on $\mathbb{G}_m$-loops, $\mu$ and $p_i$ the multiplication and the projections of $\mathbb{G}_m\times\mathbb{G}_m$ (`Theory/Motivic/EtaMotivic.lean`; the route is ours).
  **Proved**: $\eta$ is a natural homomorphism and commutes with the suspension, so it acts on the homotopy sheaves of $\operatorname{SH}(S)$ (`SH.stablePiEta`, `StableEta.lean`); the colimit is that of $\pi_{m+j,j}(\mathbb{1})$ along $\eta$ (`isIso_etaPeriodicPiToEtaColimPi`,
  `EtaPeriodicComparison.lean`). **Not proved**: that this $\eta$ is the multiplication by the Hopf map (up to a sign), and that the colimit is the homotopy sheaf of $\mathbb{1}[\eta^{-1}]$.
- **Completed spheres** (`MotivicCompletion.lean`): `SphereCompletion k ℓ` is an object of $\operatorname{SH}(k)$ with a map from the sphere that has the universal property of the localization at $\mathbb{1}/\ell$;
  `SphereCompletionAtPrimeEta k ℓ` the same at $\ell$ and $\eta$; `CompletedStablePi` its homotopy sheaf. **Proved**: two completions are isomorphic. **Not proved**: that one exists, or that it is the completion of the literature.
  A statement takes every completion as given; without the existence it could be empty.
- **Covers**: `MotSpectrumOn.effectiveCover` (`EffectiveCover.lean`) and `MotSpectrumOn.veryEffectiveCover` (`VeryEffectiveCover.lean`). **Proved** are the lifting properties the construction gives. That they are Voevodsky's effective
  cover and Spitzweck–Østvær's very effective one is argued in the files and not formalized.

#### 5.1.7 Milnor and Milnor–Witt K-theory

`KM` is Morel's unramified sheaf and not the sheaf of symbols (Konrad, 2026-12-11). The reason (`research/lean-k-theory-sheaves.md`): over $\mathbb{F}_2$ the symbol $\{1+t,1+t\}$ is non-zero in $K^M_2(\mathbb{F}_2[t,(1+t)^{-1}])$ but vanishes in
$K^M_2(\mathbb{F}_2(t))$ (proved, `Theory/MilnorWitt/MilnorSymbols.lean`; that it stays non-zero in the sheaf is not formalized).

- **On flat morphisms** (`Theory/MilnorWitt/`): for a field $k$ and an integer $n$, `KM k n` (`MilnorKM.lean`, $0$ for $n<0$) and `KMW k n` (`MilnorWittSheaf.lean`) are the sheaves of unramified classes at the generic points, on the smooth schemes with the
  flat morphisms (`FlatAbSheaf`; Morel's Proposition 1.8, `UnramifiedSheaf.lean`). **Proved**: their sections over $\operatorname{Spec}k$ are $K^M_n(k)$ and $K^{MW}_n(k)$ (`KM.sectionsEquiv`, `KMW.sectionsEquiv`).
- **On all morphisms**, over a perfect field (Morel's Theorem 1.11): `KMSm`, `KMWSm`, `GWSm`, `WittSheafSm` (`Theory/Morel/SmKTheory.lean`). **Proved**: Morel's axioms, with (B5) by a route of our own
  (`MorelTransversalModel.lean`), and that the restriction to the flat morphisms is the sheaf above (`restrictFlatKMSmIso`, `restrictFlatKMWSmIso`). **Not proved**: the uniqueness in Morel's Lemma 1.12.
- **$K^{MW}$ of a ring** (`MilnorWitt.lean`): `MilnorWittK R` by Morel's Definition 2.1, `MilnorWittK.degree R n` its part of degree $n$; the ring is their direct sum (`MilnorWittK.isInternal_degree`, `MilnorWittGrading.lean`, proved). Our residue `milnorWittResidue` and Morel's `morelResidue`
  differ by the sign involution and have the same kernel.
- **$\mathbf{GW}$ and $\mathbf{W}$** (`WittSheaves.lean`): `GW k` and `WittSheaf k` are `KMW` in degrees $0$ and $-1$. **Proved** for $2$ invertible: the sections are TauCeti's Grothendieck–Witt and Witt rings (`GW.sectionsEquiv`, `WittSheaf.sectionsEquiv`). **Not proved**: the same in characteristic 2,
  and that the unramified classes are those with zero second residue in the Witt ring. Over a ring that is not a field, `GWSmOverRing` and `WittSheafSmOverRing` are the sheaves of symmetric complexes of §5.1.8, meant for $2$ invertible; that the first is `GWSm` over a perfect field of characteristic $\neq2$
  is the `Prop` `GW00EqGWSm` (`Theory/KTheory/GrothendieckWittSheaf.lean`), neither proved nor assumed.
- **$\mathbf{W}$ in characteristic 2**: `BilinearWittSheaf k` (`Interface/EtaPeriodic.lean`, `SymmetricBilinearWitt.lean`), the Nisnevich sheaf associated to $U\mapsto W(\Gamma(U))$, where $W(R)$ is the group of the invertible symmetric matrices over $R$ up to change of basis, with $[A\oplus B]=[A]+[B]$, modulo the metabolic
  forms. It needs neither a perfect field nor $2$ invertible. **Proved**: $W$ is a functor, $[A]+[-A]=0$, and the rank modulo $2$ is defined on it, so $W(R)\neq0$. **Not proved**: that the sheaf is `WittSheafSm` or `WittSheafSmOverRing` where those are meant, that its sections over a field $F$ are $W(F)$,
  and that over an imperfect field of characteristic 2 it is the unramified Witt sheaf of the source (Röndigs, arXiv 2610.03069v2, Proposition 4.7).
- **`GWtilde k`** (`GWtilde.lean`) is $\operatorname{GW}(k)\times_{k^\times/k^{\times2}}k^\times$, with its exact sequence proved. That it is $[\mathbb{P}^1,\mathbb{P}^1]$ is what the statements say.
- **`kmwToKM`** (`MilnorWittComparison.lean`) is the map $\mathbf{K}^{MW}_n\to\mathbf{K}^M_n$. **Not proved**: that it is an epimorphism of sheaves with kernel $\eta\mathbf{K}^{MW}_{n+1}$.
- **Objects of their own beside `KM`**, in no statement: the sheaf of symbols `KMSymbols`; the symbols up to pointwise vanishing `KMPointwise` (`MilnorPointwise.lean`); improved K-theory after Gabber and Kerz `KMImproved` (`MilnorImproved.lean`). The map
  `kmSymbolsToKM` (`MilnorComparison.lean`) is an isomorphism exactly when `SymbolsLocallyBijective` holds (proved, `isIso_kmSymbolsToKM_iff`). That condition is the Gersten theorem (Kerz 2009, over infinite fields); it and `ImprovedIsUnramified` (Kerz 2010, Proposition 10 (8) with (4)) are neither
  proved nor assumed.

#### 5.1.8 Quillen and hermitian K-theory

All files are in `Theory/KTheory/`. There is no axiom for the Q-construction or for hermitian K-theory (Konrad, 2026-12-14: definitions, not axioms).

- **Quillen K-theory**: `QuillenK E n` $=\pi_{n+1}(BQ(E))$ (`QuillenK.lean`), `KRing R n` for rings (`KRing.lean`). **Not proved**: that $K_0$ is the Grothendieck group (`QuillenK.ZeroIsGrothendieckGroup`, a `Prop`).
- **`GWSheaf k j n`** (`gwSheaf`, `GrothendieckWittHigher.lean`), after Schlichting (arXiv 1209.0848v3): for $n\geq2$ the homotopy groups of the Grothendieck–Witt space; for $n=1$ the group $\pi_2$ of the next space of his spectrum, because that is a commutative
  group by construction; for $n=0$ the Grothendieck–Witt group; for $n<0$ the Witt group $W^{[j-n]}$, by definition (both choices Konrad). **Proved**: the duality on bounded complexes of vector bundles
  preserves quasi-isomorphisms (`DualQuasiIso.lean`). **Not proved**: that $n=1$ is $\pi_1$ of the space (`GW1Comparison`, a `Prop` in `GrothendieckWittOne.lean`; his Theorem 5.5 with Proposition 5.6, $2$ invertible), and that the negative groups are the Witt groups (his Proposition 6.3). Where $2$ is not invertible
  this is not the sheaf of the literature.
- **`KSpSheaf k n`** is $\mathbf{GW}^2_n$ by definition; that it is symplectic K-theory (arXiv 2507.21029v1, Proposition 2.1) is not proved.
- **Asok and Fasel's sheaves** (`AsokFaselSheaves.lean`): `TprimeSheaf` ($\mathbf{T}'_n$, even $n\geq4$) is the cokernel of $\pi_{n-1}(\operatorname{Sp}_n)\to\pi_{n-1}(\operatorname{Sp}_n/\operatorname{Sp}_{n-2})$ (arXiv 1204.0770, §3), `FSheaf` ($\mathbf{F}_n$, odd $n\geq3$) that of
  $\pi_{n-1}(\operatorname{SL}_n/\operatorname{Sp}_{n-1})\to\pi_{n-1}(\operatorname{SL}_n/\operatorname{SL}_{n-1})$ (arXiv 1209.5631v4, proof of Theorem 4.3.1). So neither needs a map from $\mathbf{GW}$ to Milnor K-theory. For other $n$ they have no meaning. Their description by K-sheaves is not proved.
  `AsokFaselS` ($\mathbf{S}_n$, even $n\geq4$) and `AsokFaselT` ($\mathbf{T}_n$, odd $n\geq3$) are the cokernel of $\pi_{n-1}(\operatorname{SL}_n)\to\pi_{n-1}(\operatorname{SL}_n/\operatorname{SL}_{n-1})$ (`FirstUnstableSheaves.lean`). The source (arXiv 1204.4538v3) defines $\mathbf{S}_n$ by a map
  $\mathbf{K}^{\mathrm{Q}}_n\to\KM_n$ and $\mathbf{T}_n$ as a fibre product; **not proved**: that these are the same sheaves (its Lemmas 3.5 and 3.13 and Theorem 3.14). `SpinOddCokernel` ($\mathbf{D}_m$) and `SpinEvenCokernel` ($\mathbf{D}'_m$) are the same cokernels for $\operatorname{Spin}_{2m-1}\subset\operatorname{Spin}_{2m+1}$ and
  $\operatorname{Spin}_{2m}\subset\operatorname{Spin}_{2m+2}$.
- **Contraction** (`Contraction.lean`): `AbSheaf.contracted F j` is $F_{-j}$, with $F_{-1}(U)=\ker(F(\mathbb{G}_m\times U)\to F(U))$, sheafified. **Not proved**: that this presheaf is a sheaf already, that contraction is exact on strictly $\mathbb{A}^1$-invariant sheaves (on all sheaves it is only left exact), and that for a pointed $\mathbb{A}^1$-connected space and $i\geq1$ the sheaf $\pi_{i+j,j}$ is the $j$-fold contraction of $\pi_i$ (Morel).
- **The unit cokernel** (`IsUnitCokernelFour`): the unit map $\KMW_4\to\GWsh^4_4$ is not constructed. The statement says that the cell is the cokernel of some homomorphism whose contraction is an isomorphism; every such homomorphism is the unit map times a unit of $\GW(k)$, so the cokernel is the same (not proved).
- **$\mathbf{KQ}$** (`HermitianKSpectrum.lean`): `KQ S` is a motivic spectrum from bounded complexes of based free modules on algebraic simplices; based, because a presheaf needs strict functoriality. **Proved**: the presheaves and the structure maps (the product with the Bott
  element). **Not proved**: that it is the $\mathbf{KQ}$ of the literature where $2$ is invertible. Four steps are missing: free and perfect complexes agree Nisnevich locally; the algebraic simplices are an $\mathbb{A}^1$-equivalence; the collapsed space is contractible; the form is the Bott
  element of $\mathbb{P}^1$. `PiF0KQ` and `PiKQ` are the homotopy sheaves of its effective and its very effective cover (§5.1.6).

#### 5.1.9 Realizations

The maps are in `Interface/Maps.lean`, the constructions in `Theory/Realization/`. Each is defined on the sections over the base field.

| Map | Source | Target |
|---|---|---|
| `motivicComplex` | $\pi_{a,b}(S^{p,q})(\mathbb{C})$, $a\geq b+2$ | $\pi_a(S^p)$ |
| `motivicComplexGrp` | the same, $a\geq b+1$ | $\pi_a(S^p)$ |
| `motivicComplexSet` | the same, $a\geq b$, a function | $\pi_a(S^p)$ |
| `motivicComplexSL`, `motivicComplexSp`, `motivicComplexSpin`, `motivicComplexG2` and their `…Grp` | $\pi_{a,b}$ of $\operatorname{SL}_n$, $\operatorname{Sp}_n$, $\operatorname{Spin}_n$, $G_2$ over $\mathbb{C}$, $a\geq b+2$ and $a\geq b+1$ | $\pi_a$ of $\operatorname{SU}(n)$, $\operatorname{Sp}(n/2)$, $\operatorname{SO}(n)$, $G_2$ |
| `motivicReal`, `motivicRealGrp` | over $\mathbb{R}$, $a\geq b+2$ and $a\geq b+1$ | $\pi_{a-b}(S^{p-q})$ |
| `motivicComplexStable` | $\pi_{s,w}(\mathbb{1})(\mathbb{C})$ | $\pi^s_s$ |
| `motivicC2Stable` | $\pi_{s,w}(\mathbb{1})(\mathbb{R})$ | $\pi^{C_2}_{s,w}$ |

- **Construction**: the presheaf of equivariant maps from the complex points to a pointed space is motivically fibrant (proved, `MappingPresheaf.lean`), and the sphere maps to the one of its realization. The real map is the
  $C_2$-equivariant one followed by the fixed points. On the stems the maps come from the terms of the colimit.
- **Split groups**: a section of $G$ has a value in $G(\mathbb{C})$ at each complex point, which goes to the compact group by the unitary factor of the polar decomposition (`GroupTarget`, `GroupRealization.lean`). For $\operatorname{Spin}_n$ and $G_2$ this is the
  factor of a complex orthogonal matrix, which is real (`OrthogonalRetraction.lean`); for $G_2$ it is again an automorphism of the octonions (`isOctonionMul_polar`). The coordinates are a choice: for $\operatorname{Spin}_n$ some in which the form is the sum of the squares, for $G_2$ some in which the division octonions are the real vectors. The target for $\operatorname{Spin}_n$ is $\pi_a(\operatorname{SO}(n))$, so a rule needs $a\geq2$.
- **Proved**: over a field the sections of the sheaf are those of the presheaf (`BaseSections.lean`); the suspensions by $S^1$ and $\mathbb{G}_m$ go to the topological ones, for $C_2$ to the trivial and the sign suspension
  (`c2Val_circle`, `c2Val_sign`), which the stable maps need.
- **Not proved**: that the maps are induced by a realization functor on the unstable or stable homotopy categories, with the signs that the order of the loop coordinates brings; their naturality; that they commute with the stabilizations; that `motivicComplexSet` is `motivicComplex` on the underlying sets; how another choice of coordinates changes the maps of $\operatorname{Spin}_n$ and $G_2$; that $\operatorname{Sp}_{2n}(\mathbb{C})$ and $G_2(\mathbb{C})$ have the homotopy type of their compact groups, and $\operatorname{Spin}_n(\mathbb{C})$ that of the covering of $\operatorname{SO}(n)$; that the maps of $\operatorname{SL}_2$ and $S^{3,2}$ agree. No
  statement about them is proved. A first step to a functor $\operatorname{SH}(\mathbb{R})\to\operatorname{SH}(C_2)$ is in `BettiRealization.lean`, on presheaves only (decision 38 (a) of `research/lean-plan.md`).

- **After completion** (`SpectrumRealization.lean`, `TwoCircleHomotopy.lean`, `CompletedRealization.lean`): a rule that holds "after completion at $p$" is about a map $\pi_{s,w}(\mathbb{S}^\wedge)\to\pi(T)$ with $T$ a completion of the classical or the $C_2$-equivariant sphere. A completion of the topological sphere is a spectrum of spaces with a map from the sphere that gives its homotopy groups after $\otimes\,\mathbb{Z}_p$. The map of the rule is read through the right adjoint of realization: the motivic spectrum $G(T)$, whose spaces are the mapping spaces into the levels of $T$, and every $g$ that some map $u\colon\mathbb{S}^\wedge\to G(T)$ under the sphere induces. The statement says that there is such a $g$ and that each one has the property, for all completions on both sides. The $\pi_{s,w}$ of the $C_2$ sphere so built is the stem `C2StablePi s w` (proved). At $(2,\eta)$ the motivic sphere is completed at $2$ and $\eta$, and the $C_2$ sphere at $2$: $\eta$ is nilpotent on the underlying spectrum and acts by $\pm2$ on the geometric fixed points, so a $C_2$-spectrum on which $\eta$ is invertible has $2$ invertible, and a $2$-complete one is $\eta$-complete (our argument). **Not proved**: that $G$ is right adjoint to a realization functor; that a $u$, or a completion of either sphere, exists; that $g$ is `complexStable` or `c2StableRealization` on the classes from the uncompleted sphere.

#### 5.1.10 Hypotheses on the base field

In `Interface/Motivic.lean`; for which fields they hold is in `FieldHypotheses.lean`.

- `FiniteCdLevelFour`: $-1$ is a sum of four squares and the cohomological dimension is finite. The paper (arXiv 1906.11670v2) writes $\operatorname{cd}k$ without defining it; the dimension of the absolute Galois group over all primes is our reading.
- `IsLowDimensional`: $\operatorname{cd}k\leq2$, the supremum over all primes (Ormsby–Østvær, arXiv 1310.2970v2, Definition 1.1). At one prime $\ell$ the paper needs only $\operatorname{cd}_\ell k\leq2$; the atlas asks for more.
- `ContainsQuadClosedSubfield`: a subfield in which every element is a square. The paper (arXiv 1507.05152v2, Theorem 5.2.5) does not define "quadratically closed"; fixing it is ours.

#### 5.1.11 Ext over the Steenrod algebra

`Theory/Steenrod/`, for the pages under `/ext/`; no statement of the atlas uses it. **Proved**, for $t\leq30$ and all $s$: the dimensions of $\operatorname{Ext}$ over the classical Steenrod algebra (`finrank_extA_cmot`), over $\mathbb{C}$ (`nonempty_extC_table_cmot`) and
modulo $\tau$ (`nonempty_extModτ_cmot`; `MotivicBitExt.lean`, `MotivicBitExtMore.lean`). The resolution is output of the program `cmot`, which the kernel checks. These are theorems about Ext: nothing follows from them in Lean about the program, the Adams spectral sequence or the stems.

### 5.2 Stub generation and sync (`scripts/sync_lean_stubs.py`)

- **File mapping**: `lean/AtlasOfSpheres/Unstable/S_<p>_<q>.lean` for unstable motivic entries; for every other atlas a folder (`ClassicalUnstable/`, `MotivicStable/`, `EtaPeriodic/`, …) with
  `Entries.lean`, `Tables.lean`, `Families.lean`, `Rules.lean` as needed; the map rules in `Maps.lean`; or `lean.file`. The import list of the root file is generated too.
- **Marker blocks** with an ownership split:
  ```lean
  -- ATLAS-STUB-BEGIN: pi_3_2_of_s_2_1  sha256:<hash of the generated docstring and statement>
  /-- Atlas `pi_3_2_of_s_2_1`: ….
  Status `proved`; verification `citation_checked`; base perfect field $`k` (requires: `char_ne_2`).
  Value: GW. See [the atlas](…). -/
  theorem pi_3_2_of_s_2_1 (k : Type*) [Field k] [PerfectField k] :
      GrpSheaf.Iso (UnstablePiGrp k (MotSphere k 2 1) 3 2) (AbSheaf.toGrp (GWSm k)) := by
  -- ATLAS-PROOF (human-owned below this line)
    sorry
  -- ATLAS-STUB-END: pi_3_2_of_s_2_1
  ```
  "Status proved" in the docstring is the state of mathematics, not of the Lean proof. The generator owns docstring and statement; it never touches what follows `ATLAS-PROOF`. If the statement must change
  and the proof is no longer `sorry`, the generator refuses unless `--force-statement`.
- **Statements** are generated from `value` (§5.7), unless the item has a `lean.statement`, which takes precedence. An entry whose value is neither expressible nor stated by hand must have `lean.status: none`
  (validator error otherwise).
- **Modes**: `--check` (CI: missing declarations, drifted hashes, orphan blocks), `--generate` (create files and blocks, update headers), `--status-from-lean` (§5.3).

### 5.3 Proof-status audit

Not by regex. The script runs the program `lean/AxiomAudit.lean` (`lake env lean --run`), which gives the axioms of every declaration as `#print axioms` would, in one walk with one cache, and writes `build/lean-audit.json`. (One `#print axioms` per declaration took about 45 minutes under Lean
`v4.38.0-rc1`.) Each declaration is classified:

- `sorry`: it depends on `sorryAx`;
- `foreign axioms`: on an axiom that is neither standard nor a placeholder of ours;
- `proved modulo placeholders`: on a placeholder axiom of ours (none exists now); shown, but not `proved`;
- `proved`: only on `propext`, `Classical.choice` and `Quot.sound`.

Mismatches with `lean.status` in the YAML and with `lean/proved.txt` are reported.

### 5.4 Toolchain

Lean's dependency is **TauCeti** (`github.com/TauCetiProject/TauCeti`, Apache-2.0), pinned to one of its nightly tags `main-YYYY-MM-DD` in `lean/lakefile.toml`; `lean-toolchain` and mathlib follow TauCeti's pin (`lake-manifest.json` committed, mathlib `inherited`). The pin is a nightly and not a
release because TauCeti's toolchain tags lag far behind its homotopy theory (Konrad, 2026-12-07); so Lean may be a release candidate. The tag moves by hand, in a commit of its own, after a full build and audit (§5.3): the commands are in `lean/README.md`, "Raising the pin". The TauCeti declarations the
classical statements use are listed in `lean/AtlasOfSpheres/TauCeti.lean`.

TauCeti is **built from source**: its own olean fetcher runs unpinned remote code and is not used. mathlib comes from `lake exe cache get`. CI caches the other packages' builds keyed on `lake-manifest.json` and `lean-toolchain`, so a new pin costs one build of TauCeti. The packages are several GB, so
local work checks `df -h` first and puts them on a larger disk if needed.

### 5.5 What the site shows of it

`scripts/atlas/lean_report.py` computes `build/lean.json` (build time only, not shipped) from `lean.inventory`, the code that writes the stubs: every statement with its item, file, proof and proof state; every item or table cell without a statement, with the generator's reason and a category
(`lean.SKIP_CATEGORIES`); the pins. From hand-written Lean files it reads, as text, the declarations of the files in `lean_report.ADAPTERS` (a further file with names that statements use is added there), the companions (§5.6), and any axiom among the notions, with the statements that would need it. The proof
state is the audit's where §5.3 ran, else what `lean/proved.txt` and the file say.

- **`/lean/`** shows the counts per atlas and kind, a sample statement per atlas with a list by item, the map rules' statements, every skipped item with its reason, open values apart (§5.7), the `mathlib_targets` named by hand, the glossary of the adapters' definitions (`/lean/#glossary`), the companions and
  the toolchain. A map rule counts under the atlas it starts from, or under its target when only the target needs placeholders (Konrad, 2026-12-07).
- **Item pages** have a Lean section with the statements or the reason there is none. A table's statements are on a page of their own, `<table page>/lean/`, because they were most of a table page's text.
- **Proofs are shown as the file holds them**, never with an ellipsis (Konrad read `by …` as "nothing here", 2026-12-07); above each stands whether it is proved, with the audited axioms, or "proof not yet formalized" for `sorry`. The adapters' names link to the glossary.
- The site never calls a statement proved while it depends on a placeholder or on `sorry`.

### 5.6 Companions (Konrad, 2026-12-07)

A motivic statement is about homotopy sheaves, but the group it names is often one TauCeti defines over a field. A **companion** states that group on TauCeti's definitions and proves the value the atlas gives: $\operatorname{GW}(\mathbb{R})\cong\mathbb{Z}^2$, $\operatorname{W}(\mathbb{R})\cong\mathbb{Z}$,
$\operatorname{W}(\mathbb{C})\cong\mathbb{Z}/2$, $K^M_2(\mathbb{F}_q)=0$. Companions are written by hand in `lean/AtlasOfSpheres/Companions.lean`. Each docstring ends with a line `Companion of: id, id, …` naming the items it backs. An id that is not an item with a statement or a skip reason is listed as unknown
and not linked; a test fails on any in the real data.

- The audit (§5.3) covers them. A companion that is not `proved` fails the audit, since it has no business in the file otherwise.
- The site shows each on the pages of the items it backs, under the statements, as "the value, on TauCeti's definitions", with the helper definitions it uses; `/lean/#companions` lists them all.
- A companion never proves the atlas statement and never changes its proof status or verification level: it shows that the value is the group the atlas writes down, nothing about $\pi$.
- A companion backs an item only where its field satisfies the item's hypotheses ($\operatorname{W}(\mathbb{R})$ does not back `or_eta_periodic_witt`: $-1$ is not a sum of squares in $\mathbb{R}$).

### 5.7 How values, bounds, localizations and rules become statements

The rules below are those of `scripts/atlas/lean_terms.py`, `lean.py` and `lean_maps.py`. What they cannot express has no statement and a category that says why; nothing is stated in part without a mark.

**What a statement leaves out.** The optional field `lean_weaker` of an entry, family, table, rule or map rule says in a sentence or two what its generated statement leaves out of the text; the page shows it above the statement as "The Lean statement says less than the text." (Konrad, 2026-12-27).
`tests/test_lean_weaker.py` asks for it wherever the value has a bound `nonzero`, `contains` or `surjects_onto`, unless the item stands in the test's list of those where nothing is missing. A proof of such a statement does not prove the item: the test fails when one is proved, and then the words "proved in Lean" on that page have to change first.
The list with what a faithful statement needs: `research/lean-weaker-statements.md`.

**Values.**
- A group: $\mathbb{Z}$ is `ℤ`, $\mathbb{Z}/n$ `ZMod n`, a sum `×`, $0$ `Unit`, $A/n$ `ModN A n`, an extension $A.B$ `IsExtension` (`IsExtension'` where the group is not known to be commutative). A sheaf: `ZSheaf`, `AbSheaf.sum`, `AbSheaf.modN`, `AbSheaf.IsExtension`,
  `ZeroSheaf`; a group or a cell of an atlas without sheaves inside a sheaf is the constant sheaf `AbSheaf.const`. The statement is the existence of an isomorphism, `Nonempty (… ≃+ …)` or `AbSheaf.Iso`; it names no generator. The
  `extension` field of a value is for display and is in no statement.
- A symbol is read by level: over a field, at the level of sections, `(KMW k n).sections` (`SHEAF_SECTIONS_LEAN`), at the level of sheaves `KMWSm k n` (`SHEAF_LEAN`), and $\mathbf{GW}$, $\mathbf{W}$ over a base in `NOT_A_FIELD` as the `OverRing` sheaves. $\mathbf{W}$ at the level of sheaves in characteristic 2 is `BilinearWittSheaf k`.
- **Level** of an unstable motivic cell (§5.1.5): from the least degree $a-b$ the item allows, exact for a cell, for a family or rule the least over the integer points of a sample box that satisfy its hypotheses (if the sample misleads, `omega` fails and the file does not compile). Below the abelian level the cell is compared with
  the underlying sheaf of groups or sets of the value (`AbSheaf.toGrp`, `AbSheaf.toSet`), and an extension has no statement.
- $\pi_0$ is not a group: a variable $i$ carries `[NeZero i]`. For $a=b$ the value $0$ of a $C_2$ cell is `Subsingleton`.
- **$\mathbf{F}^{\mathbb{A}^1}$** has a rendering for the index $1$ only, at the level of sheaves of groups: `∃ F : FA1Gm k, GrpSheaf.Iso (cell) F.obj`. That a free sheaf exists is part of the statement, not a hypothesis and not hidden in a definition (unlike the completed sphere, which a statement takes as
  given). Any two are isomorphic (proved). The isomorphism is abstract: it does not name Morel's map $\theta\colon\mathbb{G}_m\to\pi_1^{\mathbb{A}^1}(\Sigma\mathbb{G}_m)$, and until `IsStronglyA1Invariant` is shown to pass to isomorphic sheaves it does not give in Lean that the cell itself is strongly $\mathbb{A}^1$-invariant.
- **$\mathbf{P}_n$** (Du) is rendered the same way with `FA1GmSmash k n`. The statement also says that $\KMW_n$ is the abelianization of the cell (`GrpSheaf.HasAbelianization`) and that its nilpotence class is $2$ for even $n$ and $3$ for odd $n$ (`GrpSheaf.HasClass`). It does not say what the
  terms of the lower central series are.
- **$\mathbf{KQ}$, $\mathbf{kq}$**: `pi_f0KQ` and `pi_kq` are `PiF0KQ` and `PiKQ`, without a rendering where $2$ is not invertible (`TWO_NOT_INVERTIBLE`: $\operatorname{Spec}\mathbb{Z}$, characteristic 2). The two items there (Röndigs, arXiv 2610.03069v2) take $\mathbf{KQ}$ from Calmès–Harpaz–Nardin, built on homotopy
  symmetric forms (his §4, first sentence, and the proof of Proposition 4.6); ours has the symmetric forms of Schlichting's complexes, which are not known here to agree with them. A hypothesis "let $E$ be this spectrum" would need its definition, and without it the name would be a placeholder.

**Bases, families, rules.**
- A base becomes hypotheses on $k$; $\mathbb{F}_q$ carries `ringChar k ≠ 2` ($q$ is odd). A requirement without a Lean rendering leaves the item without a statement (category `requirement`) instead of being dropped.
- Families and rules are quantified over their parameters, with `where` as a hypothesis. `adams_m`, `two_part`, `factorial`, `gcd24`, `prime_part` are `adamsM`, `twoPart`, `factorialZ`, `gcd24`, `primePart`; another function has no statement (category `expression`).
- A vanishing rule states the value $0$ on its region; an isomorphism rule the isomorphism of two cells. **Exponent** and **direct-sum rules**: §2.4.1, §2.4.2; at the level of sheaves a direct-sum rule has no statement, and an exponent rule only with an unnamed bound.
- **Map rules** state one property of the map: bijective, injective, surjective, split surjective (with a uniquely divisible kernel, `UniquelyDivisible`, where the text says so: `lean_maps.DIVISIBLE_KERNEL`), non-zero, image contained in $nB$, or a completion (the map induces $A\otimes\mathbb{Z}_\ell\cong B$). A map out of a cell that may be only a set (`motivicStabSet`, `motivicComplexSet`, `c2Stab`, the maps between split groups) is a function and is stated only as bijective, injective or surjective. A rule with a qualifier, or with a
  map that has no Lean definition between its cells, has no statement (categories `qualifier`, `map`).

**Localized values** (§13.11, §13.20, §13.41).
- **Where the groups are finitely generated** (`LOCALIZED_KINDS`: the classical atlases by Serre, the compact groups, and the stable $C_2$ atlas by Segal 1971, Proposition 5 and the sentence after it): the cell of an item completed at $p$ is `TensorProduct ℤ G ℤ_[p]`, a rationalized one
  `TensorProduct ℤ G ℚ`, one with a number $N$ inverted `TensorProduct ℤ G (Localization.Away (N : ℤ))`. For such $G$, $G\otimes\mathbb{Z}_p$ is the $p$-completion and, for finite $G$, the $p$-primary part. The value is read in the same localization: $\mathbb{Z}$ becomes `ℤ_[p]` or `ℚ`; $\mathbb{Z}/n$ must be a power of $p$ (completed),
  absent (rationalized) or prime to $N$ (inverted); anything else has no statement (category `localized`). A variable $i$ carries `[Nontrivial (Fin i)]`, so that the group is commutative; $i=1$ drops out. `ℤ_[p]` needs `Fact p.Prime`: mathlib has 2 and 3, `Interface/Values.lean` the primes 5 to 19, `FACT_PRIMES` lists them.
- **Motivic atlases, primes inverted or rationalized** (`TENSOR_KINDS`: stable, unstable, η-periodic, the split groups, over a field): tensor products, whatever the group, since $F[1/N]=F\otimes\mathbb{Z}[1/N]$ for every sheaf of abelian groups. Cell and value are tensored with `Localization.Away (ringExpChar k : ℤ)` for the characteristic (the exponential characteristic, 1 in characteristic 0, so that nothing is inverted there), with `Localization.Away (N : ℤ)` for fixed primes, or with `ℚ`; for sheaves by
  `AbSheaf.tensor`, the sheaf associated to $U\mapsto F(U)\otimes A$ (`Theory/Motivic/LocalizedSheaves.lean`). The value $0$ stays $0$, and an extension stays one ($A$ is flat); an extension inside a
  value of sheaves is a sheaf bound by the statement, between the localized ends. The value $\mathbb{Q}$ is `ℚ`. `KadamsQ i j`, the Adams weight $i$ piece of $K_j\otimes\mathbb{Q}$, is by the vocabulary the rational motivic cohomology $H^{2i-j}(-,\mathbb{Q}(i))$: `MotivicCohomologyGroup k (2i-j) i` tensored with `ℚ` (§5.1.3), over a field only; the Adams
  operations are not defined.
- **Stable motivic, completed at $\ell$** (§13.29) is not a tensor product. The statement is about `(CompletedStablePi k S s w).sections` for every `S : SphereCompletion k ℓ`; that one exists is not proved. $\mathbb{Z}$ is read as `ℤ_[ℓ]`, $\mathbb{Z}/n$ needs $n$ a power of $\ell$, and a quotient $A/n$ of a symbol is read as it
  stands (it is the same before and after the completion). A motivic cohomology group is completed $\ell$-adically, $\lim A/\ell^n$ (`AdicCompletion`), not tensored with $\mathbb{Z}_\ell$, because it can have uniquely divisible parts. Vanishing rules and `nonzero` bounds are stated the same way; a base rule compares the cells of two completions, one over each field. **At $\ell$ and $\eta$**, with `SphereCompletionAtPrimeEta k ℓ`, only the value $0$ and the comparison of two cells: $\pi_{0,0}$ of that completion is not $\mathbb{Z}_\ell$.
- **Unstable motivic, completed at $p$**, is read narrowly (decision 32 (a) of `research/lean-plan.md`, Konrad, 2026-12-19): `AbSheaf.tensor F ℤ_[p]` is isomorphic to `AbSheaf.tensor V ℤ_[p]`, and only for a value $V$ that is a finite $p$-group. Since $\mathbb{Z}_{(p)}\to\mathbb{Z}_p$ is faithfully flat this says that $F\otimes\mathbb{Z}_{(p)}$, the
  $p$-primary part of a torsion sheaf, is $V$; it says nothing about a completion of $F$ ($F\otimes\mathbb{Z}_p$ is one only for finitely generated $F$). A completion of sheaves may later replace it, with this reading as a lemma.
- **"Rationally 0" on a sheaf of groups** is `GrpSheaf.IsLocallyTorsion`, every section locally of finite order (decision 36, Konrad, 2026-12-19: the reading until a rationalization of sheaves of groups exists; the docstring of the statement marks it). On abelian sheaves it is $F\otimes\mathbb{Q}=0$ (proved, `LocallyTorsion.lean`). A localized rule whose range has cells of several levels is cut in the
  data, one rule per range (decision 35 (b), Konrad, 2026-12-19); the generator does not split a range.
- **Without a statement**: a completed value in which a symbol other than motivic cohomology stands alone; a value other than $0$ completed at $\ell$ and $\eta$; the rationalization of a sheaf of sets, and of a sheaf of groups with a value other than $0$; any other localized item; localized rules other than vanishing rules, base rules at a completion and exponent rules with an unnamed bound; localized map rules, except two kinds: a map completed at $p$ between two cells of `LOCALIZED_KINDS`, stated for `localizedHom ℤ_[p] f`, that is $f\otimes\mathbb{Z}_p$; and the η-periodization completed at $p$ (§13.19), which is stated as the bijectivity of
  `completedEta` on a region closed under $\eta$. Among those left out are the realizations to the completed $C_2$-stems: `C2CompletedStablePi` belongs to the second model (§5.1.2) and no realization of completed spheres leads to it.
- $\pi^s_m[1/2]$ and $\pi^s_m[1/p]$ for the characteristic $p$ are symbols of values, `TensorProduct ℤ (StableStem m) (Localization.Away (2 : ℤ))`.

**Bounds of open values** (§2.3.1).
- `contains A` is `∃ f : A →+ G, Function.Injective f`, `surjects_onto A` is `∃ f : G →+ A, Function.Surjective f`, `nonzero` is `Nontrivial G`, joined by `∧`; for sheaves `AbSheaf.Contains` (a mono), `AbSheaf.SurjectsOnto` (an epi) and "not isomorphic to `ZeroSheaf`".
- The LaTeX of a bound is read as a term with the symbols of the vocabulary, a family's `@{p}` as its parameter; over a $p$-adic field $\mathbb{Z}/2^{\nu_2(q^{j}-1)}$ is read with `residueOrder p k`, the number of elements of the residue field. A bound that is not a term, or has an extension in it, leaves its item among the missing ones (category `bound`); so does a bound on a localized value (category `localized`).
- A bound $A\otimes\mathbb{Q}$ on an integral item bounds the rationalized cell. A value with one unknown end ($A.\,?$ or $?\,.B$) states the other end in the same way; an extension in that end is a group or sheaf bound by the statement.
- `order` (§2.3.2) is `Nat.card (TensorProduct ℤ G ℤ_[p]) = p ^ e`, or `∃ e : ℕ, min ≤ e ∧ e ≤ max ∧ …` for a range. `Nat.card` of an infinite type is 0, so this says that $G\otimes\mathbb{Z}_p$ is finite; for a finite $G$ the number is the order of the $p$-primary part (`card_tensor_padicInt`, `PadicTensor.lean`, proved). Only for an item completed at the same $p$, on a classical cell that is finite by Serre's theorem (of a sphere, a stable stem or $\operatorname{Sp}(n)$); any other `order` leaves its item among the missing ones (category `bound`).
- On a sheaf of groups ($a=b+1$) only `surjects_onto` is stated, as `GrpSheaf.SurjectsOnto`: a homomorphism onto the abelian sheaf, locally in the Nisnevich topology.
- An open value whose bounds are only a `note` has no statement (category `open`). It counts as open, not as missing (Konrad, 2026-12-18): the report, `/lean/` and `STATUS.md` list such values apart.

**Direct sums of sheaves** (§2.4.2). The cells of a motivic unstable rule are sheaves of sets, of groups or of abelian groups by their degrees $a-b$. The statement has one isomorphism for each level that all its cells can have: with `SetSheaf.prod` from degree 0, `GrpSheaf.prod` from degree 1, `AbSheaf.sum` from degree 2, each for the cells whose degrees allow it.

---

## 6. Static browser (`web/`) and site

### 6.1 Stack

No framework: a Node program (`web/build.mjs`) writes every page as static HTML, with **KaTeX at build time** (no KaTeX JavaScript is sent), and a few
small ES modules in `web/assets/` for the explorer, the lists and the form. Reasons: a strict content security policy (`script-src 'self'`), every page can
be read without JavaScript, few pinned dependencies.

### 6.2 Pages

| path | content |
|---|---|
| `/` | the classical unstable explorer, with the atlas cards below (§6.3) |
| `/<atlas-path>/` | explorer of one atlas; a paged atlas (one grid per sphere or group) opens on its `default_target`, under the atlas's own heading and a sentence on what it holds |
| `/<atlas-path>/s/<…>/` | the grid of one target of a paged atlas, e.g. `/motivic-unstable/s/3-2/` |
| `/<atlas-path>/e/<id>/` | **canonical entry page**: statement, value, sketch, citations with locators, techniques, implications, verification, Lean, "cite this" (BibTeX and stable address), dataset version |
| `/<atlas-path>/f/<id>/`, `/t/<id>/`, `/r/<id>/` | a family with its conditions and cells; a table; a rule |
| `/<atlas-path>/t/<id>/lean/` | a table's Lean statements, one per value (§5.5) |
| `/classical-unstable/s/<n>/`, `/classical-stable/stem/<k>/` | what the atlas knows of one sphere, of one stem; a stem's page also has the same stem over ℂ, over ℝ and with an action of $C_2$, by weight from 0 to the stem |
| `/maps/`, `/maps/<id>/` | the maps between atlases and the exact sequences; per map its example, map rules and sources (§13.50) |
| `/open/`, `/open/groups/`, `/open/<atlas-path>/`, `/open/solved/` | open problems (§13.4, §13.13, §13.22); the groups not determined, together and by atlas; the settled problems |
| `/first-unknown-stable-stem/`, `/orders-of-stable-stems/` | §13.45 |
| `/ext/` and the pages below it, `/tables/`, `/real-forms/` | the Ext tables, charts and the explainer (§13.38, §13.44, §13.47); the tables of the atlas; the real forms (§13.59) |
| `/tools/`, `/tools/speed/`, `/tools/others/` | the atlas's own programs (§13.38); what they cost (§13.50); computational tools of others (§13.17) |
| `/corrections/`, `/corrections/<id>/` | mistakes in the literature and the atlas's own (§13.14); `/dissent/`, the former name, forwards |
| `/techniques/`, `/techniques/<id>/` | per technique a summary, where there is one a worked example, both with locators, and its coverage; "Highlight in the atlas" opens a view in which the technique highlights at least one cell; an open cell is never highlighted |
| `/notes/`, `/notes/<id>/`, `/notes/<slug>/`, `/notes/history/works/` | notes (§13.7) and essays; a note is also shown in the drawer of the cells it is about and on the page of its stem |
| `/refs/`, `/refs/<id>/` | bibliography; a work: what it contains, what was read, what cites it, how many cells show a value that cites it and how many of them cite nothing else (§13.49, §13.50; `export_cells.resting`) |
| `/lean/`, `/lean/statements/…`, `/lean/definitions/`, `/lean/elsewhere/` | what is proved, and which stems follow from named hypotheses (`#conditional`; these count nowhere as proved); every statement by atlas and of the maps, with the items skipped and why; the notions and companions; formalizations in other projects (§5.5, §13.50) |
| `/progress/`, `/news/` | §13.35; what is new |
| `/new-results/` | what the atlas concludes itself (§13.61) |
| `/conventions/`, `/about/`, `/impressum/`, `/privacy/` | texts in `web/content/*.md`; `/conventions/` is §1 for readers |
| `/contribute/`, `/submissions/` | the write path (§14.4); built with `SPHERES_WRITE=0` they say that it opens soon |
| `/data/` and the files below it, `/atlas.json`, `/atlas.schema.json` | the data, their schemas and a page that explains them (§13.25, §13.26) |
| `/lean-proved.json`, `/lean-audit.json`, `/llms.txt`, `/robots.txt`, `/sitemap.xml` | for programs; the audit only if the build had one |

### 6.3 Grid explorer

- **The console** (Konrad, 2026-12-04): rows of rounded buttons above every explorer. *Atlas*: links, on a board with the signs of the atlases (§13.30).
  *Groups*: the atlases of the groups acting on spheres. *Spectra* (§13.40). *Base*, *Coeff.* (ℤ · ℚ · ℤ₍ₚ₎ · ∧ₚ · [1/char] and the prime $p$, §13.15) and *Show* (sections or
  sheaves): the current choice is filled. Hovering or focusing a button previews its view in the grid, clicking keeps it. A row with one choice is
  disabled. The default level is **sections** wherever an atlas has both. On a phone the console folds to one line.
- **Filters**, folded under the grid: the axes (§1.3); status, with "proved" in three parts: `lean` (proved in Lean here), `literature` (proved in the
  literature, not in Lean here) and `own` (concluded here, §13.43), `?status=proved` meaning all three; verification (all, or only checked); the techniques
  the atlas uses, by category, highlighting where one is primary, where it is primary or contributory, or dimming the rest. A counter says how many shown
  cells and how many catalogued results involve the chosen techniques.
- **Cells**: a short value, typeset at build time (§13.23, §13.24); the status by **colour and glyph**: Lean proved in Lean, ✓ proved, ∴ concluded here, ✓* announced,
  ◐ conditional, ◇ conjecture, ? open. Further marks: ↔ carried over from another atlas or base, ∧₂ ℚ [1/p] localized, † more hypotheses than the base gives,
  "sh" a sheaf shown in the sections view, ⚠ a proved value that differs from the computed one (§13.15), · empty here but linked to another atlas, a dotted underline for
  unverified. A value given by a vanishing rule is grey, a cell with nothing catalogued is hatched: empty means "nothing catalogued", never "open". The legend
  under the grid and the conventions explain the marks.
- **The drawer** opens on a click: value, base, status, verification and source first, then the other atlases, the statement with citations, the notes
  (§13.9), and links to the item's page, to "Add information" and to "Report a mistake" (§14).
- **Sphere picker** (paged atlases): a popover beside the heading; the choice keeps the base and the filters.
- **State**: the whole view is in the address (`base`, `level`, `axes`, `hl`, `verif`, `coef`, `p`, `status`, `tech`, and `#cell=`), so a view can be shared. A
  value not allowed there falls back to the default. The only thing kept in the browser is the choice of light or dark, while it differs from the system's.
- **Data**: a page names a data module of its atlas and loads it (§13.23); without JavaScript the reader sees the static table of the default view.
- **Accessibility**: a real `<table>` with row and column headers, keyboard navigation with a roving tabindex, visible focus, `prefers-color-scheme` and
  `prefers-reduced-motion`.
- **Wild guesses** (for fun): the drawer of a cell without a known value (empty, or `open_unknown`) has a row *Wild guess* with the guess and its reason:
  the value another atlas has there, as if the map in between were an isomorphism. A conjecture from the literature comes first, then a
  link at the same base, stabilization before realization and underlying, completion and $C_2$ maps, real realization and fixed points last; with no link,
  $\mathbb{Z}/2$. A guess never contradicts what the atlas knows of the same group (Konrad, 2026-12-16; `web/lib/guess.mjs`): proved values at a prime, also
  those of the 2-primary base, the rank, the bounds (*contains*, *surjects onto*, *nonzero*, *order*), exponent rules and proved suspensions. The first link
  that fits is the guess; if none does, the best one is corrected prime by prime, and the reason says so. Where a known fact cannot be compared (a sheaf, a
  K-group), the guess is the one known bound, or there is none. The build stops on a guess that contradicts a fact. A guess is drawn muted and
  italic in a dashed outline with ⚂ (a die; not "?", which means open) and the words "not mathematics", as on `/open/` (§13.22).

### 6.4 Implications

The drawer's "In other atlases" (§13.9), the entry pages and `/maps/` show the links between cells: the computed target, what is known about the map, and the
target's own value.

### 6.5 Site build and deploy

- **Settings.** `site/site.env`: `SITE_ORIGIN`; `STAGING` (1: every page `noindex` with a banner, `robots.txt` forbids all; 0: `robots.txt` allows every robot
  except on `/api/` and `/mod/` and names the sitemap); `PUBLIC_REPO` (empty, or `https://github.com/<owner>/<repo>`); `BING_SITE_VERIFICATION`. The imprint (`SITE_AUTHOR`,
  `SITE_AUTHOR_URL`, `SITE_CONTACT`, `SITE_ADDRESS`) is in the gitignored `site/site.local.env` (start from `site/site.local.env.example`; on the server the publisher reads a file of
  its own); the build stops without it. `SPHERES_WRITE` (0 or 1) builds the site without or with the write path.
- **`site/build.sh`** checks the format, makes the bundle (`--strict`: here a warning of the validator stops the build too), runs `web/build.mjs` into `dist/`, stamps release, commit and date from git, and writes `.br`, `.zst` and `.gz` files
  (`PRECOMPRESS=0` leaves them out).
- **The build fails** (`web/site/check.mjs`) on an unfilled placeholder, a tag shown as text, a broken link or anchor, a page above 2 MB, a missing data module, a script
  other than the site's own or an inline handler, JSON-LD that does not parse, a missing or repeated title or description, a title above 130 or a description
  outside 50 to 160 characters, a wrong canonical address, or a sitemap that is not exactly the pages that may be indexed.
- **Dates in the sitemap** (`web/site/dates.mjs`): `<lastmod>` says when the content of a page last changed (a commit in `.git-blame-ignore-revs` only formats and does not count): the newest date (added, checked) of the items it shows, or for a text,
  a data file or the Lean part the last commit that changed the file. Never the build's date; without the whole git history, pages of the second kind have none.
- **Titles in search results**: a page whose own title does not name the subject ("Notes", "References") gives a longer one for `<title>` (`searchTitle`); a table's description
  says how many groups it holds and which.
- **`site/deploy.sh`**, two modes, `DEPLOY_MODE` in the gitignored `site/deploy.local.env`. `rebuild`, the one in use, asks the publisher on the server to build `origin/main`
  (§14.5); HEAD must be `origin/main`. `files`, the script's default and the way without a publisher, uploads a tree built with `SPHERES_WRITE=0`: it checks that `dist/` is
  complete, that HEAD contains `origin/main` and that `data/` equals it. `DRY_RUN` may only be `1` or unset; the first line of output says which. Every push and
  every deploy waits for Konrad's word. The steps, and how to go back, are in `docs/MAINTENANCE.md`.
- **The server** (DNS, web server, users, units) is managed from a repository of its own; this one only delivers files.
- **Trusted Types**: only `web/assets/html.js` turns a string into markup in the browser, through the one policy `spheres`, and only strings of our own build or code; what a
  reader typed, the address or an answer of `/api/` goes into the page as text (`el()` in `dom.js`). The header `require-trusted-types-for 'script'; trusted-types
  spheres` holds browsers to it; its switch is `spheres_trusted_types` in the server repository. `web/test/trusted-types.test.mjs` fails on any other place that writes HTML, and `service/dev.py` sends the header, so that the browser tests run under it. There is no
  report address: a report would carry data about a visitor.
- **`/.well-known/security.txt`** (RFC 9116, `web/lib/security-txt.mjs`): GitHub's private report and the Impressum as contacts. A test fails from 60 days before it expires;
  whoever maintains the site renews it (`docs/MAINTENANCE.md`).
- **Privacy**: no request to another host, no analytics, no cookies, fonts served by the site itself.

---

## 7. Repository layout

```text
data/atlas.yaml        the data; README.md: the sources behind some tables; data/ext/: the large Ext tables, README.md: how each was made
schema/                the JSON schema of the data
scripts/               Python: validate_atlas, fmt_atlas, build_browser_data, sync_lean_stubs, apply_contribution, …
  atlas/               the library: loader, checks, findings, kinds, expr, terms, domain, engine, model, candidates, lean*, contrib
  tables/, stems/      the programs that write data/ext/; the arguments on the stable stems (scripts/README.md)
  leads/, literature/  the search for new papers; the tools of the literature campaign (its data are not in git)
service/               the write path (§14): web, mod, publish, store, drafting; dev and fake_claude for local use
web/                   the site's generator: build.mjs, site/ (pages in site/pages/), lib/ (pure helpers), content/ (texts)
  assets/              what the browser gets; test/ (Node tests), e2e/ (Playwright)
lean/                  generated statements, one folder per atlas, and Maps.lean; by hand: Core.lean, Interface/, Theory/, …
                       (lean/README.md says what each file is)
site/                  settings, build and deploy scripts
tests/                 pytest and its fixtures
docs/                  DECISIONS.md, MAINTENANCE.md, VERIFICATION.md with verification/ (older parts of the log of checks)
research/              open notes and plans; each says at its top what is decided
paper/                 a draft, paused
check.sh               everything CI checks, locally
```

At the top level: `README.md`, `SPEC.md`, `STATUS.md` (what exists, with generated numbers), `TODO.md` (open tasks only), `CHANGELOG.md`, `CONTRIBUTING.md`,
`SECURITY.md`, `CITATION.cff`, `LICENSE`, `LICENSE-DATA.md`, `THIRD_PARTY_NOTICES.md` (generated).

---

## 8. CI (`.github/workflows/ci.yml`)

Runs on a push to `main`, on pull requests, every night and by hand. Actions are pinned by SHA. The jobs, each its own machine:

| job | what it does |
|---|---|
| `checks` | in a pull request, no verification level may rise (`scripts/check_levels.py`); ruff, prettier, mypy, the generated Lean statements are in step with the data, Node tests |
| `tests` | pytest in two parts; it also validates the data and their format |
| `site` | builds the site with the example imprint and hands it on |
| `browser` | Playwright on that site, in three parts |
| `data-and-site` | passes if the four above do |
| `lean` | `lake build`, the axiom audit (§5.3), the debt report |

The Lean job does not build when `main` has a green run with the same key, a hash of everything the job reads (`scripts/lean_key.py`). When it builds, it starts from the
last build of `main`. The nightly run builds without that shortcut and runs the slow tests on the whole atlas. A pull request does not have to update the counts, the
progress graph and the preview images (`LANE=1`, `lean/README.md`); `main` does.

CI runs on GitHub's machines and stays there: a public repository must not use the owner's own runner, where the code of anyone's pull request would run.

`./check.sh` runs the same locally, and the pre-push hook runs it. `LEAN=0` leaves the Lean build out, `LEAN=1` forces it. A second workflow, `leads-gate.yml`, checks the
pull requests of the leads pipeline (`research/leads-pipeline.md`).

---

## 10. Milestones

What is still to do, by milestone, is in `TODO.md`. M0 to M8 (scaffolding, schema and validator, site, Lean statements, the family of atlases, value terms, typed domain) are
done; M9 is §15.6.

## 11. Assumptions

1. Site and data are in English.
2. Python 3.14 for the tools and in CI (`.python-version`); 3.13 stays supported, because the server runs it. Node 22 or later. All dependencies are pinned with lockfiles;
   Lean, mathlib and TauCeti as in §5.4.
3. No analytics and no request to third parties.
4. Pushes, releases, deploys and changes on the server need Konrad's word each time.

## 11a. Display windows

- `atlases[].display` in the YAML gives each atlas's window, and nothing else does. The unstable motivic and $C_2$ atlases give `p_max`, `q_max`, `m_max`, `t_max`; their $m$ starts at
  $-1$ and their $t$ at $-q$. The other kinds give a minimum and a maximum per axis (the spheres' $n$ starts at 1). Atlases of groups with a stable group have one more row,
  $n=\infty$, written `inf` (§13.36).
- **The boundary of the known stays visible** (Konrad, 2026-12-04): `display` is the least that is shown. If the last column (the stem $k$ of the classical and étale
  atlases, the Milnor–Witt stem $m$ of the stable motivic and $C_2$ atlases) has no cell without a value, `build_browser_data` widens the window to the first column
  that has one, looking at most 120 columns further, and prints the new end, which is then to be written into `display`. E032 uses `display`.
- Titles may contain `$math$`; HTML renders it, `<title>` and plain labels get a Unicode rendering.

## 12. Verification and evidence

What was read for an item, and by which rules, is in `docs/VERIFICATION.md`; decisions are in `docs/DECISIONS.md`. The rule in one sentence (Konrad, 2026-12-04): the cited statement
is read at its locator before an item becomes `citation_checked`, and what cannot be confirmed stays `unverified` with a reason.

---

## 13. The family of atlases

The atlas is a family of atlases of homotopy groups, one per homotopy theory. Each has its own entries, grid, sources and
conjectures; the comparison functors between the theories are maps between the atlases. Side by side one sees which values are
forced, which are only constrained, and whether a conjecture is consistent with the other theories.

The subsections stand in the order in which the features were added; code and notes cite their numbers. By subject:

| Subject | Subsections |
|---|---|
| Data model: atlases, items, sources, verification | 13.1, 13.4–13.7, 13.10, 13.13, 13.14, 13.17, 13.27, 13.42, 13.43, 13.46, 13.49 |
| Maps, transport, constraints | 13.2, 13.3, 13.5, 13.12, 13.19, 13.29 (base rules), 13.33 |
| Localized and completed values | 13.11, 13.15, 13.19–13.21, 13.24, 13.29, 13.41 |
| Atlases and bases of spheres | 13.16, 13.18, 13.40 |
| Groups | 13.34, 13.36, 13.37, 13.54, 13.56, 13.57, 13.59 |
| Elements and relations | 13.39, 13.52, 13.53 |
| Ext and stems | 13.38, 13.44–13.47, 13.58 |
| The site | 13.8, 13.9, 13.22–13.26, 13.28, 13.30–13.32, 13.35, 13.45, 13.48, 13.50, 13.51, 13.55 |

### 13.1 Atlases

| id | groups | indices | base / context |
|---|---|---|---|
| `classical_unstable` | $\pi_{n+k}(S^n)$ | $n\ge1$, stem $k$ | integral, 2-primary |
| `classical_stable` | $\pi_k^s$ | stem $k$ | integral, 2-primary |
| `motivic_unstable` | $\pi_{a,b}(S^{p,q})$ | as §1 | field / scheme, as §1.5 |
| `motivic_stable` | $\pi_{s,w}(\mathbb{1}_k)$ | stem $s$, weight $w$ | field / scheme |
| `c2_unstable` | $\pi^{C_2}_V(S^W)$ | $V,W\in RO(C_2)$ | $C_2$ |
| `c2_stable` | $\pi^{C_2}_V(\mathbb{S})$ | $V\in RO(C_2)$ | $C_2$ |
| `etale` | $\pi_a(S^p)^\wedge_\ell$ | as classical | $\ell$-adic |
| `eta_periodic` (§13.16) | $\pi_m(\mathbb{1}_k[\eta^{-1}])$ | Milnor–Witt stem $m$ | field, char $\neq2$ |
| `classical_su`, `classical_so`, `classical_sp` (§13.34) | $\pi_i(\operatorname{SU}(n))$, $\pi_i(\operatorname{SO}(n))$, $\pi_i(\operatorname{Sp}(n))$ | size $n$ of the matrices, degree $i$ | integral, 2-primary |
| `exceptional` (§13.37) | $\pi_i(G)$ for $G_2$, $F_4$, $E_6$, $E_7$, $E_8$ | rank $n$ of the group, degree $i$ | integral, 2-primary, 3-primary, primes $\ge5$, primes $\ge11$ |
| `motivic_sl`, `motivic_sp`, `motivic_spin`, `motivic_exceptional` (§13.54, §13.56) | $\pi_{a,b}(G)$ for the split groups | size $n$ of the matrices or rank, $(a,b)$ as for spheres | as `motivic_unstable` |
| `c2_su`, `c2_spin`, `c2_sp`, `c2_exceptional` (§13.57) | $\pi^{C_2}_{i+b\sigma}(G)$ for the compact groups with the involution of the split form | size or rank $n$ of the compact group, $(a,b)$ as for spheres | $C_2$ |
| `classical_spectra` (§13.40) | $\pi_k(E)$ for ko, ku, tmf and the $K(1)$-local sphere | number $e$ of the spectrum, degree $k$ | integral, 2-primary, 3-primary |

An atlas is a record under `atlases` in `data/atlas.yaml`: its bases, its window (`display`), its default target and base. Its *kind* in
`scripts/atlas/kinds.py` gives the index names, the coordinates of the grid and the condition for a valid cell. Every entry, table,
family and rule names its atlas (`atlas: <id>`).

### 13.2 Maps between the atlases

A map (`vocabularies.maps`) has a `kind`, `from` and `to` (atlases), optionally the property its source base needs (`requires_property`) or
the list of source bases on which it exists (`bases`), and the base it lands on (`to_base`). Its index transformation belongs to the kind and stands in `kinds.py`. The kinds:
`complex_betti`, `real_betti`, `c2_betti`, `etale`, `completion`, `underlying`, `fixed_points` (geometric for spheres), `stabilization`,
`eta_periodization`, `evaluation`, `j_homomorphism`, `stable_j_homomorphism`, `covering`, `inclusion`; for the spectra the unit maps, `complexification` and
`tmf_to_ko` (§13.40). An implication links two cells of two
atlases.

### 13.3 Constraints and possible values

For every cell the build collects what the maps say: a value transported along a proved isomorphism, a quotient or subgroup forced by a
surjection or injection, a vanishing forced from either side. These appear as constraints with the chain of reasoning and the weakest
status and verification along it, never silently as values stated by a source. The checks of §13.5 compare values, conjectures included, with them.

### 13.4 Two lists of work

- `/lean/`: the statements, across all atlases, that are to be proved in Lean, with what they need (§13.17).
- `/open/`: conjectures, problems and open cells across all atlases, with what the other atlases say about them.

### 13.5 Items, transport, addresses

- $C_2$ atlases use Dugger–Isaksen's indexing ($S^{p,q}$ with $p-q$ trivial and $q$ sign
  representations; stems $\pi^{C_2}_{s,w}$), which makes $C_2$-realization the identity on indices.
- The étale atlas is indexed like the classical one ($\ell$-completed $S^n$). Galois weights over finite fields are not modelled.
- **Tables** are values taken over from a published table: one source list, one verification, many cells. **Map rules** say what a map does
  on a region (Freudenthal, Dugger–Isaksen). An entry's implication is `{via: <map>, property, qualifier}`, with `at_base` for the base at
  which the map is taken. Properties of a map rule: `iso`, `injective`, `surjective`, `split_surjective`, `completion`, `nonzero`,
  `image_in` (§13.12); an implication may also say `zero` or `unknown`.
- **Transport** goes along proved, unqualified isomorphisms (map rules or implications) in both directions, and forward along
  proved map rules with property `completion` (classical → étale, `bousfield_kan_completion`). The value is marked "↔", takes the weaker
  status and verification, and names the maps in `via`. The passes repeat until nothing new comes, at most 16 maps far, so
  a value goes along a chain (motivic → classical → stable) with the weakest status and verification of the chain. It never
  returns to a slot it passed through. A value that names its own target cell (`pi^s_k` at stem $k$) is not carried. A
  map rule with `level: sheaf` between motivic atlases carries unlocalized sheaf values, at sheaf level. Completion turns a value $A$ into
  `T.complete(A)` ($\mathbb{Z}\mapsto\mathbb{Z}_\ell$, $\mathbb{Z}/n\mapsto(\mathbb{Z}/n)^\wedge_\ell$, summand by summand). What a cell
  must lack to be filled: §13.20.
- **W065** reports two cells joined by such an isomorphism that hold different values, or an étale cell that is not the completion of its
  classical cell. A symbolic `\pi^s_k` is resolved against the classical stable atlas before comparing.
- `default_base` is the base an atlas opens on, one of its `bases`; without it the first. The motivic stable atlas opens over ℂ. `?base=` names any base but the default.
- Addresses: `/<atlas-path>/`, `/<atlas-path>/s/<p>-<q>/` for paged atlases, `/<atlas-path>/{e,f,t,r}/<id>/` for entries, families,
  tables and rules; `/maps/`, `/open/`, `/lean/`. The path is the id with hyphens, except `/su/`, `/so/`, `/sp/`.

### 13.6 Migration from schema 1

Done. The addresses of schema 1 have no redirects.

### 13.7 Notes and essays

- **Notes** (`notes`): `{id, kind, title, text, about, citations, verification}` and optionally `discovered` (a year). `about` lists cells as `{atlas, source, target?}`; without
  `target`, in a paged atlas, it means every target. `kind` is `numerology` (why a number is what it is: how 264 arises in
  $\mathbb{Z}/264\oplus\mathbb{Z}/2$; shown as "Why this number?"), `interpretation` ("What it means") or `beyond` ("Beyond the atlas": what the literature knows and the atlases do not
  show as cells). They are written by Claude from the cited passages, under **E046** (at most 160 words, at most two quotations of at most 15 words, a locator on every citation), with the
  verification levels of results.
- **Where.** In the drawer of each cell named in `about`; on `/notes/` in three sections (Numerology, Interpretation, Beyond the atlas), each from the oldest
  discovery to the newest: by the year of the oldest `original` (or role-less) source cited, else of the oldest source. The page of a stable stem lists the notes about it under "Why this group", essays first, each with title and first sentence.
- **Essays** have a page each, `/notes/<slug>/`; the texts are in `web/content/essays/`, the lists in `web/site/essays.mjs`. Some have notes, which stay as captions to the cells and link to
  their essay. E046 does not apply; every statement in an essay comes from its notes or names its source with a locator, and a step of our own is marked in the text and listed in the log
  of checks. The essays of the series on weights, $\tau$, the maps and the like have at most 1,150 words (the motivic sign: 500).
- **The order on `/notes/`**: the history first, as the overview, then three suggested orders (`ESSAY_PATHS`), then the essays in groups (`ESSAY_GROUPS`). Each chapter of the history ends
  with a line of the essays on the same matter, and each essay names its chapter (`HISTORY_CHAPTERS`). The build fails if an essay is in no group or in two, or in no chapter or in two.
  "Next" at the end of an essay is the next one of its group.
- **Citations in an essay**: `[@Id]` or `[@Id, p. 3]` becomes a number that links to the list of references at its end, in
  alphabetical order (`web/lib/essay-cite.mjs`). An `Id` is a reference of the atlas or an entry of `web/content/essays/<slug>.refs.json`, a work that supports
  nothing in the atlas; such works are marked ∘ and say what was read.
- **The history**, `/notes/history/`, is told through the works the atlas uses and has no notes of its own. `/notes/history/works/` lists every work that something in the
  atlas cites, by decade (`web/lib/works.mjs`; personal letters are left out). Its rules: `research/history-lens.md`.

### 13.8 The selected cell, carried across atlases

- Clicking a cell selects it: a frame in `--sel` (orange, light and dark), its row and column numbers in the same colour. The address holds the
  selection: `#cell=<id>` with the drawer open, `#sel=<id>` without. Escape closes the drawer and keeps the selection; Escape again clears it.
- The atlas buttons of the console then lead to the corresponding cell, with the drawer open if it is open here. Without a recorded link
  the button leads to the atlas. Nothing is guessed.
- The corresponding cell is one of the cell's recorded links (`correspond` in `grid-core.js`), ranked: the cell this one was
  reached from; a map starting from the base shown (real realization over ℝ); stabilization, then complex realization or
  underlying, then the others (`MAP_RANK`, shared with the wild guesses); the same value; the smallest indices. Over a stable stem this gives
  the first unstable cell of the stable range ($\pi^s_3\to\pi_8(S^5)$).
- The reached-from cell travels in the address (`&from=<atlas>:<id>`), because the explorer stores nothing in the browser (§11a).
- Every link to another atlas opens it over a base: the base the link is evaluated at (`at_base`; a map into this atlas names a base
  of the other one, stabilization keeps the base), else the only base the map is defined over; a map out of this
  atlas defined over the base shown, into an atlas that has it, uses that base. "Copy link" in the drawer copies the address of the
  cell without `&from=`.

"Go to a group", below the grid of the home page, opens a cell from its usual spelling: `pi_23(S^9)`, `π₂₃(S⁹)`, `20-stem`, `pi_7(SU(3))`, `pi_6(G_2)`, and with two degrees `pi_{3,2}(S^{2,1})`,
motivic, or $C_2$-equivariant where `C_2` is written. Where the atlas has no such group, a sentence says why. The typed text stays in the browser. `web/assets/find-core.js` reads it (tests: `web/test/find.test.mjs`).

### 13.9 Reading the explorer

- **Drawer order.** Value, base, status, verification and source; then "In other atlases"; then the statement and citations of the
  source; then the notes.
- **In other atlases** is grouped by atlas and, within an atlas, by map, one line per cell. At most three links per atlas show at once,
  isomorphisms first; the rest, and every link about whose map nothing is recorded, are behind "+N more". Items are named by
  their titles, with the id in the tooltip, here and wherever items are listed.
- **Coordinates** read the same in every atlas: the indices of the group, then those of the sphere, in the atlas's order
  (`i = 6, n = 3`; `a = 6, b = 4, p = 3, q = 2`; `k = 3`), then in parentheses the derived ones the axes use.
- **Sphere selector** (paged atlases): a popover beside the $S^{p,q}$ heading with the spheres in a grid (rows $q$, columns $p$), each named as
  its page names it ($S^{1+\sigma}$ in the $C_2$ atlas), with the number of cells with a value. It keeps the base and the filters.
- **Empty atlases** say so above the grid ("Nothing is catalogued in this atlas yet"). Counts on cards: §13.43.
- **Coverage.** The Source line under the grid (§13.25) says what each source table covers; outside these ranges an empty cell means not entered yet, not unknown.
- **Technique pages** link to each atlas the technique is used in, with it highlighted (`?hl=contrib&tech=<id>`).

### 13.10 Tables keep their original sources

When a table is ingested, the original sources are ingested too where possible; at least their attributions are recorded (Konrad, 2026-12-04). A table, or a
single cell whose sources differ, carries several citations. Each may have a `role`: `transcribed_from` (read at its locator; `citation_checked`
refers to it), `original` (the computation or proof), `exposition` or `confirmation`; without a role nothing is said. `second_hand: true`: the attribution is taken from another source and this one was
not read; it never raises the verification level. The values and locators below show the shape only:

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

- **E088**: a citation both `transcribed_from` and `second_hand`. **E089**: an item at `citation_checked` whose own citations are
  all second hand. **E014**: an unknown reference, also in a cell's citations. A cell's citations do not change the table's verification level.
- Shown with every citation list ("(original; second hand, not read)"), in the drawer ("Sources of this cell"), in the note column of
  the table page, and under "Cited by" on `/refs/`.
- **Sources not yet seen.** A reference of which no version has been read, because no copy is at hand, carries `not_seen: {wanted, searched}`:
  what reading it would settle, and where and when it was looked for. Every citation of it is `second_hand` (**E091**). `/refs/` lists
  these works in a section of their own ("Sources not yet seen"), so that a reader with access can help. The field goes once a copy has been read.

### 13.11 Localized values

Konrad, 2026-12-04: values known only after a localization enter, with a note. A note alone let such a value pass for an integral one, so the data marks it.

- **Field** `localization` on an entry, table, family or rule, or on a base (`vocabularies.bases`), when every value there is localized, with an optional `note`:
  - `{kind: completion, at: <prime>}`: the groups of the sphere completed at $p$; with `eta: true` completed at $p$ and $\eta$ (§13.29);
  - `{kind: inversion, at: char}`: the exponential characteristic of the base inverted; or `at` a list of primes (§13.41);
  - `{kind: rationalization}`: the groups tensored with $\mathbb{Q}$, no `at` (§13.20).

  A value is localized when its item or its item's base is. It is written as the localized group itself: `Z_2` for
  $\mathbb{Z}_2$ (a built-in atom, §15.2), `Z/8` for the 2-part of $\mathbb{Z}/24$, `0` when the localized group vanishes.
- **Resolver.** A localized value ranks below every integral one on the same cell and base, whatever its origin; between localized
  values the usual order holds. Ranking only orders: the bundle keeps, per cell, level and base, every other value, best first
  (`others`, `model.ranked`). Transport along an isomorphism keeps the localization; along an isomorphism that holds only after a localization
  the value is brought to it first (§13.19). No ℓ-completion is made of a localized value. A cell symbol (`pi^s_k`) is never resolved to a localized value.
- **Comparison.** The same localization compares as usual. An integral value is completed at $p$ before it is compared with a
  value completed at $p$ ($\mathbb{Z}\mapsto\mathbb{Z}_p$; $\mathbb{Z}/q$ kept for $q$ a power of $p$, else dropped), so `Z/24` agrees with a
  2-complete `Z/8` and disagrees with `Z/4` (**W068**). Different localizations, free text and opaque summands are not
  compared; an inverted characteristic only on bases that fix it (§13.15). An integral vanishing rule applies to a localized
  value (0 localizes to 0), except to one completed at $\eta$ (§13.29); a localized vanishing rule does not apply to integral values.
- **Validator.** **E034**: a misplaced localization (completion at a number that is not a prime; given on an item whose base is
  localized already; a base specializing one with another localization). **E035**: `Z_p` in a value of an item that is not completed at $p$.
  Two explicit values on one cell and base conflict (**E060**) only when their localizations agree. The same holds for a family against
  an entry or table cell (**E062**, zero against nonzero, and **W063**); otherwise the integral side is localized first (W068 if they then
  differ), and an open integral family (`?`, nonzero) says nothing about a localized $0$. A family is also compared with the zeros of
  vanishing rules (**E061**) and of other families (E062), one finding per pair, where its value is certainly not $0$: a concrete
  summand, or an integral sheaf $\KMW_n$, $\GW$, $\W$, $\KM_n$. A group that is only named, as $K^{(1)}_2\otimes\mathbb{Q}$, may be $0$. The
  cross-atlas check W065 and the exponent rules (**E069**) localize the same way; the map-rule checks E085 and W086 use integral values only.
- **Which completion.** The $H\mathbb{F}_2$-nilpotent completion, to which the motivic Adams spectral sequence converges, is the 2-completion only
  over the fields described in §13.29; over other fields it is the $(2,\eta)$-completion. So `{kind: completion, at: 2}` is right for Adams spectral
  sequence values over $\mathbb{C}$, $\mathbb{R}$, finite fields, $p$-adic and number fields, where $\operatorname{cd}_2(F[i])$ is finite; the note says which.
- **Grid.** A localized main value has a mark, `∧₂` (completed at 2), `[1/p]` (characteristic inverted) or ℚ, with its meaning in the legend, the drawer and on the item's page. A cell that has an integral value and also a localized one shows both: the
  integral value and, as a small second line, the best localized value with its mark (`∧₂ ℤ/8`; `secondValue` in `grid-core.js`), but never a rationalized value and never a
  localized $0$. The drawer lists every value known on the cell and base ("All values here"), the main one first.
- **Lean.** Which localized values have a statement, and in what form: §5.7. The others are listed as skipped (category `localized`).

### 13.12 Map rules that constrain without an isomorphism

- `nonzero`: the map is not zero on any cell of the region. `image_in: {multiple: n}`: its image lies in $n\cdot B$, $B$ the target group;
  $n$ is an integer or an expression in the source coordinates, evaluated per cell and recorded on the edge. The shape:

```yaml
- id: landweber_fixed_point_image
  map: fixed_points_c2_stable
  where: s == w and s > 0
  property: image_in
  image_in: {multiple: 'landweber_b(s)'}
```

- Neither carries a value: transport uses only `iso` and `completion`. An `iso`, `surjective` or `split_surjective` that holds only after a
  completion (§13.19) does not count for E085: the map need not be onto integrally.
- Checks, one finding per map rule. **E085**: a nonzero map whose source or target is $0$ there, or that an entry's implication calls `zero`; an
  `image_in` with $n>1$ on an edge where an unqualified `iso`, `surjective` or `split_surjective` holds onto a nonzero target; an
  `injective`, `surjective` or `split_surjective` between two known groups that have no such map (rank, order, exponent, number of
  generators at each prime). **W086**: an `image_in` whose target is known and is not $\mathbb{Z}$. **E050**: `image_in` missing or on
  another property, a multiple that does not compile or is below 1 in the region. Localized values are not used, since a group
  that vanishes after completion need not vanish.
- Shown on the page of the map (property and $n$), in the drawer ("image in 16ℤ by …") and on entry pages. In Lean (`Maps.lean`) they are
  `f ≠ 0` and `∀ x : A, ∃ y : B, f x = (n : ℤ) • y`; a multiple with a function such as `landweber_b` has no rendering (skip category `expression`).

### 13.13 Problems with a history

Problems without a cell (the telescope conjecture, the Kervaire invariant problem) are items of the collection `problems`:

```yaml
problems:
  - id: telescope_conjecture
    title: Ravenel's telescope conjecture
    status: refuted                     # open | proved | refuted | partly
    statement: >-
      For a finite p-local complex of type n with a v_n-self-map, the telescope has the Bousfield class of K(n).
    history:                            # oldest first; each step with a located source
      - {date: 1984, event: stated, ref: Ravenel1984, locator: '10.5 (p. 404)'}
      - {date: '2023-10', event: 'false for every prime and every n ≥ 2', ref: BurklundHahnLevySchlank2023, locator: 'Theorem A'}
    about: [{atlas: classical_stable}, {atlas: classical_stable, source: {k: 126}}]   # atlases or cells
    verification: {level: unverified}
    added: '2026-12-04'
```

- `status` is the problem's own (`partly`: settled in some cases, open in others), not one of the statuses of values. `date` is a year (integer)
  or `YYYY`, `YYYY-MM`, `YYYY-MM-DD`. `second_hand: true` marks a step known only from `ref`, which reports it. A step may have a `note`.
- `asked` ("Minami, 1995") and `remaining` (what is left, in one phrase, no more than the statement says) are optional in the schema; a
  test wants `remaining` for every problem not settled.
- Checks: E020 (ids share one namespace with the other items), E014, E023/E025 for `about`, E045 verification, E046 (at most 160 words, brief quotations), **W087** steps
  not in the order of time. No Lean, no values, no transport.
- `/open/` begins with a table of the problems that are open or partly settled: problem, theory, `asked`, year of the last step, `remaining`.
  The settled ones are on `/open/solved/`; `/open/` keeps a line and the anchor for each. The drawer of a cell named in `about` shows the
  problem ("Problems about this cell"); `/refs/` counts problems under "Cited by". Contributions may add or replace them (`collection: problems`).

### 13.14 Corrections: mistakes in the literature

The collection `errata` holds misprints, mistakes and disagreements in the literature, and passages not understood.

- **Item** `{id, kind, title, statement, correction?, sources, about?, resolution, atlas_choice, verification, added}`. `sources` are `{ref, locator, says}`,
  `says` a short paraphrase. `about` names cells as in notes. `statement` says what is wrong or in dispute, `atlas_choice` what the
  atlas enters and why.
- **`kind`**: `misprint` (an obvious typo, settled by the source's own text or its authors), `error` (a wrong statement, with the reason), `gap` (a step of a proof that
  fails; the theorem stands, or was not examined again), `superseded` (a computed value that later work corrected), `disagreement` (sources
  disagree and it is unclear who is right), `citation` (a wrong attribution or locator), `unclear` (shown as "Didn't understand").
- **The line to correct**: `correction: {ref, place, printed, correct}` says what to change in one's copy of the paper; `ref` is one of the `sources`. The title says it too: "paper, place: X should be Y".
- **States**: `resolution: {state, basis?, text, by?}`, `by` a list of `{ref, locator}`. `open`: it is not settled who is right, or what was meant. `resolved`:
  `by` names what settles it and `basis` on whose word: `authors` (a later text by the authors or some of them), `other` (another source),
  `source` (another line of the paper itself) or `atlas` (our own argument, which no source read states). Page and drawer
  show the basis in place of "resolved". What our own argument settles is `resolved` with basis `atlas`, also against a published table or theorem; the text says that nobody has refereed it and names what is left. Lean has the last word. An entry stays `open` where we have no argument, or one that covers only a part.
- **`unclear`** is a passage the atlas could not settle by reading it at its locator on the page image: a probable
  misprint whose correction is not certain, a statement with two readings, an index or convention that cannot be translated with
  confidence, a step that could not be followed. One source is enough; `atlas_choice` says what is entered meanwhile, often the cautious reading or nothing. It
  stays `open` until an expert or a later source settles it. If the resolution shows what it was, the entry takes that kind (`misprint`,
  `error`, `citation` or `disagreement`), its statement says what is wrong instead of asking, and the verification note keeps when it was `unclear` (Konrad, 2026-12-10).
- **Scope.** A mistake of the atlas itself is corrected in the item and in `docs/VERIFICATION.md`; if a public value or rule changed, the same commit adds a line to
  `web/content/corrections.md` (what, was, is, since, why). A web table that is not literature gets an erratum only with a reference record of its own.
- **Verification** as for results: `citation_checked` only when both sides were read at their locators. A step the atlas draws itself is said in
  the note. The wording says what the sources say, not who erred.
- **Validator**: E014 (`sources`, `by`), E023/E025/E030/E032 (cells of `about`), E045, E046 (quotations of at most 15 words in `says`,
  `statement`, `resolution.text`, `atlas_choice` and `correction`), E020, and **E048**: a disagreement with fewer than two sources; a
  resolved erratum without `by` or `basis`; an open one with `basis`; a `correction` of a paper that is not among the `sources`; a
  resolved misprint whose `by` cites none of its sources (an author's personal communication counts when it is one of the sources).
- **Site**: `/corrections/` ("Corrections"; `/dissent/` forwards) has four sections: the atlas's own corrections; the open entries; the corrections as a table by paper
  (paper and place, printed, should be, how we know); the settled entries without such a line. Each entry has a page (§13.50) with its sources, cells,
  resolution, the atlas's choice, and a link to the form by which an author can object. The drawer of a cell named in `about` shows a line per
  erratum; `/refs/` says how many errata name a reference. Contributions add and replace errata like other items (§14.2).

### 13.15 Coefficients view

The console has a row *Coeff.* beside *Base*: **ℤ** (integral, the default) · **ℚ** · **ℤ₍ₚ₎** · **∧ₚ** · **[1/char]**, with the prime $p$ from 2, 3, 5, 7, the primes at which the data has completed
values, and the primes that divide a torsion group of the atlas. The address holds it (`?coef=Q|loc|comp|inv`, `&p=3` for ℤ₍ₚ₎ and ∧ₚ). `[1/char]` is
offered only on atlases with a base that fixes its characteristic. In a view other than ℤ a cell shows, in this order:

1. **Proved**: a value whose localization matches the view: `{kind: completion, at: p}` for ∧ₚ, `{kind: inversion, at: char}` for [1/char],
   `{kind: rationalization}` for ⊗ℚ. There is no marker for ⊗ℤ₍ₚ₎, so that view has no proved values.
2. **Computed by the atlas**: the group functor applied to the cell's integral value, only where that value is a finitely generated abelian
   group given explicitly (ℤ, ℤ/n, sums, powers; family values evaluated per cell; cell symbols such as `pi^s_3` resolved to integral
   values): $\otimes\mathbb{Q}$ ($\mathbb{Z}\mapsto\mathbb{Q}$, torsion $\mapsto0$), $\otimes\mathbb{Z}_{(p)}$, $\otimes\mathbb{Z}_p$ (the
   $p$-completion of a finitely generated group: $\mathbb{Z}\mapsto\mathbb{Z}_p$, $\mathbb{Z}/n\mapsto\mathbb{Z}/p^{v_p(n)}$), and
   $\otimes\mathbb{Z}[1/c]$ for the characteristic $c$ the base fixes. The field `characteristic` of a base is `0`, a prime, or
   `{at_least: n}` for an unknown prime $\geq n$: $\mathbb{F}_q$ with $q$ odd has `{at_least: 3}`, $\operatorname{Spec}\mathbb{Z}_{(p)}$ with $p>5$
   its residue characteristic, `{at_least: 7}`; characteristic 0 inverts nothing. Where the answer depends on the unknown prime (3-torsion over
   $\mathbb{F}_q$) or the base does not fix its characteristic (a perfect field, $\operatorname{Spec}\mathbb{Z}$), nothing is computed. Such a
   value stands in the formula font, in invariant factors, the view's mark in colour; the drawer says "Computed by the atlas" and from which value.
   It is the functor applied to the group, and the group of the localized sphere where localization is exact. For ∧ₚ it is the group of the $p$-completed sphere only when the group one degree lower
   is finitely generated too ($\operatorname{Hom}(\mathbb{Z}/p^\infty,\pi_{n-1})=0$), which the drawer says and the atlas does not check.
3. **Nothing**, when the cell has no integral value but one localized otherwise; the drawer says why.
4. **The integral value, muted, with the mark ℤ**, when it is not finitely generated or not explicit ($\mathrm{GW}(k)$,
   $\mathrm{K}^{\mathrm{MW}}_n(k)$, $\mathrm{W}(k)$, an extension that need not split, `π^s_3 · ?`, `?`). The drawer says why and, for ∧ₚ, that completing the sphere and
   completing that group may differ (the Ext and lim¹ terms of $0\to\operatorname{Ext}(\mathbb{Z}/p^\infty,\pi_n)\to
   \pi_n(X^\wedge_p)\to\operatorname{Hom}(\mathbb{Z}/p^\infty,\pi_{n-1})\to0$).

- Where a proved and a computed value meet, they are compared as in W068; if they differ, the cell carries ⚠ and the drawer a warning. W068 compares a value with the
  characteristic inverted with the integral one inverted at the characteristic of every shared base that fixes it: `Z/24` over a field of
  characteristic 2 agrees with an inverted `Z/3`; over $\mathbb{F}_q$, `Z/8` differs from an inverted `Z/4`, while `Z/24` against `Z/8` depends on $p$ and is
  not compared. **E034** also reports a base `characteristic` that is neither 0 nor a prime.
- **Code.** The bundle carries the structured form `fg` of an explicit finitely generated group: `[rank, torsion prime powers]`, with the primes of
  the ℤ_p as a third part for a $p$-adic value (`scripts/atlas/coefficients.py`). Functors, rendering and comparison run in the browser (`web/assets/coef.js`); the
  cases both halves must agree on are in `tests/fixtures/coefficients.json`.
- **Display only**: no Lean, no transport, no finding besides W068.

### 13.16 The η-periodic atlas

- **Groups.** `eta_periodic`, path `/eta-periodic/`: $\pi_m(\mathbb{1}_k[\eta^{-1}])$. Since $\eta\colon\mathbb{G}_m\wedge\mathbb{1}\to\mathbb{1}$ is inverted,
  $\pi_{s,w}(\mathbb{1}[\eta^{-1}])$ depends only on the Milnor–Witt stem $m=s-w$: one index, one grid row per base. In Bachmann–Hopkins' notation (§2.4.2,
  §2.4.7) the group is $\pi_m(\mathbb{1}[\eta^{-1}])_0(k)=\pi_{m,0}$, and $\pi_m(-)_j$ does not depend on $j$.
- **Bases**: those of the motivic stable atlas that are fields of characteristic $\neq2$ (perfect $k$ with the requirement $\operatorname{char}k\neq2$,
  characteristic 0, $\mathbb{C}$, $\mathbb{R}$, number fields, $\mathbb{F}_q$). Bachmann–Hopkins need no perfectness; the atlas's general base is perfect,
  which only narrows the claim. The algebraically closed base is left out, since it does not exclude characteristic 2.
- **Map** `eta_periodization`, $\pi_{s,w}(\mathbb{1})\to\pi_{s-w}(\mathbb{1}[\eta^{-1}])$ over the same base, on the listed `bases` (E024 checks them against the target
  atlas). Ormsby–Röndigs prove it an isomorphism in the range of `or_eta_periodic_witt` (characteristic 0, finite
  cohomological dimension, $-1$ a sum of four squares, $w\geq\max\{3m+5,4m\}$). There is no map rule for it, because the two sides are written
  differently ($W$ against $W[1/2]\otimes\pi^s_m\oplus W/2^{\nu}$, equal only under that hypothesis) and W065 would compare them.
- **Values**: Bachmann–Hopkins, Theorem 8.1, over every field of characteristic $\neq2$: $W$ in stem 0;
  $W[1/2]\otimes\pi^s_m\oplus\operatorname{coker}(8n\colon W_{(2)}\to W_{(2)})$ in stem $m=4n-1>0$;
  $W[1/2]\otimes\pi^s_m\oplus\ker(8n\colon W_{(2)}\to W_{(2)})$ in stem $m=4n>0$; $W[1/2]\otimes\pi^s_m$ otherwise (so $0$ for $m<0$). The cokernel is
  $W\otimes\mathbb{Z}/2^{\nu_2(8n)}$, the kernel the $2^{\nu_2(8n)}$-torsion of $W$. Symbols: `W_half_pi_s` for $W[1/2]\otimes\pi^s_m$, `W_tors` for the $N$-torsion
  ${}_N W$, `pi_s_odd` for $\pi^s_m[1/2]$; `two_part(n)` is the largest power of 2 dividing $n$. Over $\mathbb{C}$ ($W=\mathbb{Z}/2$) and $\mathbb{R}$ ($W=\mathbb{Z}$) the families are written out as
  specializations that the source does not print.
- The window is fixed at stems $-1$ to $24$: every stem has a value, so the build's widening to the first open column does not apply.
- **Lean**: `EtaPeriodicPi k m : AbSheaf k` (§5.1); statements as for the motivic stable atlas.
- **Not there**: the earlier results as confirmations (Guillou–Isaksen and Andrews–Miller over $\mathbb{C}$, Guillou–Isaksen over $\mathbb{R}$, Wilson over
  $\mathbb{Q}$ and fields with $\mathrm{cd}_2\le2$, Ormsby–Röndigs); the real realization $\mathbb{1}_{\mathbb{R}}[\eta^{-1}]\to\mathbb{S}[1/2]$
  ($\eta\mapsto\pm2$) as a map; Röndigs' vanishing in stems 1 and 2 as a confirmation.

### 13.17 Machine efforts: formalizations and computational tools

The end goal is the whole atlas checked in Lean. The atlas records what exists elsewhere, to coordinate rather than duplicate (Konrad, 2026-12-05).

- **`efforts`**: one record per formalization or tool.
  - `kind`: `formalization` or `tool`. `system`: `lean4_mathlib`, `lean4_project`, `lean3`, `lean2_hott`, `coq`, `coq_hott`, `unimath`, `agda_hott`,
    `agda_unimath`, `cubical_agda`, `arend`, `rzk`, `isabelle`, `other_prover`; `program` for tools.
  - `status`: `in_mathlib`, `mathlib_pr_open`, `project_complete`, `project_in_progress`, `announced`, `abandoned`; for tools `available`, `unmaintained`.
  - `what` it states or computes, `where` (URLs, with declaration names in `decls`), `people` as publicly credited, `year`, `about` (item ids), `notions`,
    `translatable: {to_mathlib, note}`, `reference`, `note`, `unconfirmed`; for tools `range`, `language`, `license`, `maintained`, `extend`; and `checked` (`on`, `by`, `sources`).

  A record states what its sources say on that date. It is never a proof of an atlas value, and a value computed by someone else's program enters the atlas only
  through the publication that reports it.
- **`formalization_targets`**: statements offered to formalization groups, well posed with mathlib's own definitions or the atlas's: `item`, `statement` (the key of its one Lean
  statement), what is `missing`, `why` it is within reach, what it `needs`, `difficulty` (`low`, `medium`, `high`), `note`. A target without `statement` needs mathlib only
  and stands in a list of its own. The build refuses an open target whose item has a proved companion and no `note`.
- **Validation**: **E090** for an effort or target naming an unknown item, E014 for an unknown reference; the schema ties `kind` to `system` and `status`.
- **Site**: `/lean/` has the targets, also as `/lean/targets.json` with the Lean statements and sources. `/lean/elsewhere/` has "In mathlib and on the way" (Lean 4
  efforts) and "Other proof systems" in three groups: HoTT, older Lean, other. `/tools/others/` lists the tools by task (`TASKS` in
  `web/site/efforts.mjs`). An item's Lean section links the efforts about it.
- Every notion of a statement is a definition; `web/build.mjs` refuses to build when `lean.json` lists a placeholder. The generator and the audit still know the concept (§5.6).

### 13.18 p-adic fields

- **Base** `p_adic_field`, on the motivic stable atlas only: a finite extension $F$ of $\mathbb{Q}_p$; properties field, perfect, char 0, infinite, `p_adic`, `hko_2`;
  characteristic 0. It specializes `char0_field`, so every item over fields of characteristic 0 without further requirements applies.
  No complex or real embedding: no realization evaluates there.
- **Odd residue characteristic** is a requirement of the items, `residue_char_odd`, satisfied by no property. As with `q_1_mod_4` over $\mathbb{F}_q$,
  such an item applies to `p_adic_field` itself and to no other base.
- **Requirements** `cd_le_2`, `nonreal` and `finite_cd_level_4` are satisfied by `p_adic`. Sources: Ormsby–Østvær name local fields among the
  low-dimensional fields, those with $\operatorname{cd}\leq2$ (arXiv 1310.2970v2, abstract), and low-dimensional fields of characteristic $\neq2$ are nonreal (their Theorem 6.2).
  Every quadratic form of dimension $\geq5$ over $F$ is isotropic (Scharlau, *Quadratic and Hermitian Forms*, Chapter 6, Theorem 4.2, p. 217). The atlas's step: applied to
  $\langle1,1,1,1,1\rangle$ it gives $-1$ as a sum of four squares.
- **Values** (Ormsby 2011) depend on the residue field ($\nu_2(q-1)$ and similar), so they enter as bounds or opaque symbols, 2-complete (§13.11; $\operatorname{cd}_2(F[i])$ is
  finite, so the $H\mathbb{F}_2$-nilpotent completion is the 2-completion).

### 13.19 Map rules after localization

Many comparison theorems hold only after completion; Dugger–Isaksen's $\mathbb{R}$-motivic to $C_2$-equivariant isomorphism is one of 2-completed stems (`dugger_isaksen_iso`, `dugger_isaksen_inj`).

- **Field** `localization` on a map rule or an entry's implication: `{kind: completion, at: p}` or `{kind: rationalization}`, only on `iso`, `injective`,
  `surjective` and `split_surjective`. A `qualifier` is free text for what is neither (the completion at 2 and $\eta$ of
  Belmont–Guillou–Isaksen, in `bgi_iso` and `bgi_inj`) and blocks transport.
- **Transport.** Along a proved isomorphism after localization, a value is brought to that localization before it is carried
  (`localize_nf`, shared with W068): $\mathbb{Z}/24$ arrives as the 2-complete $\mathbb{Z}/8$. A value that is not concrete (opaque summands, free text, `?`) or is
  localized otherwise is not carried. An integral value never comes from a localized isomorphism. Where an integral and a localized isomorphism both hold on an edge, the integral one is used.
- **Assumption.** For completion at $p$ the atlas computes $A\otimes\mathbb{Z}_p$ of the integral group $A$. That is the group of the
  $p$-completed sphere only when the group one degree lower is finitely generated (§13.15), as W068 assumes too. The rule cites the completed statement; this computation is the atlas's step.
- **Checks.** W065 and **W066** compare the two cells of such an edge after bringing both values to the rule's localization. E085 and
  W086 do not use a localized isomorphism or surjection. **E081**: a localization on a map rule or implication that is an inversion or a completion at a number that is not a prime, that
  stands on a property which carries no value (`completion`, `nonzero`, `image_in`, `zero`, `unknown`), or beside a `qualifier`.
- **Display.** "(after 2-completion)" on the page of the map, in the drawer and on entry pages.
- **Lean**: no statement (skip category `localized`), with one exception: an `iso` of the η-periodization out of the stable motivic atlas, completed at a
  prime, on a region closed under $(s,w)\mapsto(s+1,w+1)$ (checked on a box of integer points) is stated as $\eta:\pi_{s,w}\to\pi_{s+1,w+1}$
  being bijective on the sections of every completion of the sphere (`completedEta k S_k s w`, `SH.stablePiEta` at `SphereCompletion k ℓ`). The periodization is the
  colimit along $\eta$, so on such a region it is an isomorphism exactly when $\eta$ is, and that is what the source states
  (`gheorghe_isaksen_eta_local`). The periodization of a completed sphere has no Lean definition.

### 13.20 Rationalized values

- **Field** `localization: {kind: rationalization}` (no `at`): every value is the group tensored with $\mathbb{Q}$, written with the atom `Q`
  (`Q + Q` for $\mathbb{Q}^2$, `0` for a torsion group) or with opaque symbols.
- **Terms.** `Q` is a summand of its own in the normal form (`qrank`); it is never integral, $\mathbb{Q}\otimes\mathbb{Z}/n=0$, and its ℓ-adic completion is kept
  opaque. `rationalize` sends $\mathbb{Z}$ and $\mathbb{Q}$ to $\mathbb{Q}$ and torsion to 0; it gives nothing for opaque, ℓ-adic or $p$-adic summands.
- **Comparison.** An integral value is rationalized before it is compared (W068: $\mathbb{Z}\oplus\mathbb{Z}/2$ agrees with $\mathbb{Q}$). **E036**: `Q` in a value of an item that is
  not rationalized. **E037**: a rationalized value with a summand $\mathbb{Z}$, $\mathbb{Z}/n$ or $\mathbb{Z}_p$.
- **Sources**: `data/README.md`.
- **Shown in the ℚ view only** (Konrad, 2026-12-06). Elsewhere the grid shows no rationalized value: the next value that is not rationalized takes its place; with none
  the cell looks empty. The drawer lists it. The structured form of $\mathbb{Q}^r$ is `[r, []]`. A rationalized value does not fill a column when the build widens a window to its first open column.
- **What does not block.** A rationalized value does not count as "a value there" for the rules that fill only empty cells: transport along an isomorphism,
  ℓ-completion along a map, direct-sum rules (`_rational` in `scripts/atlas/model.py`). Along an isomorphism without localization the whole group is carried also into a
  cell that has only a localized value (`_gives_more`): $\pi_{50}(S^{26})$ is stable, so it shows $\pi_{24}^s$ and not only the 2-primary part from a table.

### 13.21 A completed base filled from the integral one

- A base whose `localization` is `{kind: completion, at: p}`, in an atlas that also has a base without localization, shows in each cell without a value of
  its own the $p$-completion of that cell's explicit integral value. It is computed and drawn as in the ∧ₚ view (§13.15, item 2); the drawer names the integral
  value and its source. This concerns the bases `two_primary` and `three_primary` of the classical atlases and of the compact groups. A value of the base's own always wins.
- Only in the views ℤ and ∧ₚ with the same $p$; in another view the base shows only its own values.
- Display only: no statement, no transport, no Lean. The base is not a specialization of `integral`, and no map evaluates there.
- **Code**: `fillBases` (`web/site/console.mjs`) gives the page `fill = {base: [from, p]}`; `cellShows` (`grid-core.js`) decides per cell; tests in `web/test/grid.test.mjs`.

### 13.22 Subnavigation, and wild guesses on `/open/`

- **Subnavigation** (`subnav()`, the `sub` option of `page()`): long pages start with a `<nav class="lcars">` in the console's look: rows with a caption and
  rounded buttons, a second line saying what or how much is there. Plain links to the page's own sections, so it works without JavaScript and with the keyboard;
  each row a list; nothing in it is pressed or current, except beside the text (§13.31).
- **Wild guesses.** Each open cell without a value (`open_unknown`) shows, in its own column, the guess that the explorer's drawer shows (§6.3): the same
  `guessFor`, the same reason, per base, bases with the same guess on one line. Muted, in a dashed outline, with the die ⚂, never in the colours of a value; the words "wild guess, not mathematics" stand in the drawer, and on a
  page of open cells once, above the table. A status that every cell of such a page has is said above the table too, not in each row; a conjectured cell has a value and gets none. A guess that contradicts what the atlas knows of
  the group is corrected, and the build stops at a contradiction (`web/lib/guess.mjs`). Display only: no statement, no data.

### 13.23 Pages of sane size

- **Simple formulas as plain HTML** (`web/lib/plainmath.mjs`). An inline formula made of letters, digits, Greek letters, `\mathbb` `\mathbf` `\mathrm`
  `\operatorname` `\mathbin`, the usual operators and relations, groups, sub- and superscripts, primes, `\bar` `\tilde` `\hat` over one letter, `\pmod` and `\bmod` is written as text in KaTeX's fonts and classes
  (`<span class="katex ktx">`). KaTeX still checks every formula; one that would not look like KaTeX's own output keeps KaTeX's markup. Screen readers get a value as plain text (`Z/84 + (Z/2)^2`).
- **The grid's data in modules**, `assets/data/<atlas>[-<sphere>]….<hash>.js`, written by `web/site/grid-data.mjs` and `explorer.mjs`, so that the first view parses only what it shows. `/` and `/classical-unstable/` share theirs.
  - The grid (`data-src` of the table): what holds for the whole atlas, the names of the other files, the number of cells shown in each view without filters, and the cells of the first step with what a cell of the grid shows.
  - `…-more`: the cells of a later step of a large grid (`CORNERS`). `data-next` names the one that a wide screen draws at once.
  - `…-cells`: the details that the drawer adds (sources, links, guesses, notes, bounds), in files of about 200 kB; a cell of the grid names its file (`f`). Selecting a cell loads that file, and `items.<hash>.js` with the titles of all results, one for all atlases.
  - A filter or an address of a cell that is not here yet loads the steps it needs. A file that does not load is named where its content would stand; the rest of the page goes on.
  - Modules and not JSON: while the write path is off, the server's CSP says `connect-src 'none'`, and `import()` needs only `script-src 'self'`.
- **What the drawer copies in a module of its own**, `…-cards.<hash>.js` (`data-cards`): the statements, notes and corrections of the page's cells as templates. It loads when the first cell is opened. If it does not load, the drawer has the value, its source and the link to the entry's page.
- **Files kept for good** (`web/site/assets.mjs`). The scripts and the style sheet are in `assets/data/site.<hash>/`, the fonts and KaTeX's style sheet in `assets/data/fonts.<hash>/`. The server lets a browser keep everything below
  `/assets/data/` without asking again, so a second page loads none of them. `/assets/style.css` stays for the pages of the submission service. A deploy sends the new files before the pages and removes the old ones last.
- **Long tables** (more than 40 rows, `tablewrap long`) are laid out when they come near the screen (`content-visibility`), not in print.
- **Long lists of cells.** The page of a family with more than 200 cells gives them as ranges of the last index for each sphere or group, with the first and the last linked; the raw data list every cell.
- **Without JavaScript** the page shows the static table of the default view, each cell linked to its source. If loading the module fails, the page says so and keeps the table.
- **The unstable classical atlas**: its static table ends at $S^{35}$ and stem 73 (the last of `CORNERS`), as does the explorer's first drawing on a wide screen; on a phone that ends at $S^{20}$ and stem 24; on the home page it ends at $S^{10}$ and stem 15 (`HOME_CORNER`), and the script draws the first part over it. The rest is added when the reader moves past
  the edge, asks for the whole grid or follows a link there. Its open cells are on two pages, to $S^{24}$ and from $S^{25}$ on (`OPEN_SPLIT`).
- **The check**: `web/build.mjs` fails on an HTML page above 2 MB and on a `data-src`, `data-next` or `data-cards` without its module.
- **On a phone** the tables of values on the pages of spheres and stems, the open problems and the open cells stand with the cells of a row under one another (`04-tables.css`), so that no column is off the screen.
- **The normal case once.** The table of a sphere has ✓ for a value that is proved in the literature with its citation checked by Claude, and says above the table what ✓ means; every other status is written out.
- **Column widths** (`fitTables` in `web/lib/tables.mjs`, for every page) are set by the build as `--cw` on the cells of the first row with one cell in every column, so that no URL or Lean name widens the page. On a phone a wide table scrolls.
- **Without a mouse** (`web/assets/reach.js`, on every page). A box that scrolls sideways is a stop for the Tab key while it does. A
  badge for the verification is a button that shows what was checked, and when; the build writes it as text with a title, so the pages stay small. On
  a screen of 34rem or less the page under the open drawer is `inert`. No heading skips a level. What can be pressed is 24 px high. With forced
  colours the marks of the map, the bars and the pictures keep their own (`24-reach.css`). `web/e2e/access.spec.mjs` tests all of it.

### 13.24 Values shown as what they are

Display only: no value, status rule or verification level changes.

- **No integral value.** In the ℤ view a cell whose value is localized is muted, with its mark at full size before the value: $\pi_{33}(S^8)$ shows "∧₃ 0", not "0". Its
  drawer says "Value: not catalogued integrally", gives the localized value on its own row with its mark and meaning, and the status as that value's ("proved (the
  3-complete value)"). A link `#cell=` opens the drawer on the value the cell shows.
- **Hypotheses on the base.** Where an item needs more than the base shown gives (`base.requires`, §2.2), the bundle keeps it with the value (`requires`), the drawer's Base row says it as
  entry pages do ("perfect field $k$, with char $k\neq2$, …"), and the cell carries † before its status glyph.
- **Display form** (`terms.tidy`, applied by `finish` in `build_browser_data.py`): summands flattened, zeros dropped, equal summands merged into a power; when every summand is
  $\mathbb{Z}$, $\mathbb{Q}$, $\mathbb{Z}_p$ or $\mathbb{Z}/p^e$, ordered $\mathbb{Z}$, $\mathbb{Q}$, then by prime, each prime from the largest exponent down. A cyclic summand of composite
  order keeps the order as printed ($\mathbb{Z}/264\oplus\mathbb{Z}/2$).
- **Cell symbols.** On a group (not a sheaf, not a localized value) a value that is a bare cell symbol is replaced by the value of its cell, through the
  symbol's `cell` in the vocabulary (`cell_resolver`): over ℂ, weight 0 of the motivic stable atlas shows $\mathbb{Z}/24$ at $k=3$, not $\pi^s_3$. Status and verification are the weaker of the two.
  Only the whole value: in a sum the $C_2$ atlases' $\pi^s_k$ marks the summand the fixed point map splits off. The drawer keeps the source's writing ("As printed") and names the cells read ("Read from").
- **Divisible groups.** $K^M_n$ of an algebraically closed field is divisible for $n\geq1$. So over such a field, on a group and not a sheaf, a summand $K^M_n/m$ is dropped, also inside an extension (`terms.drop_quotients`), by the
  evaluation of the sheaf with `mod: true`, which has the source: $\pi_{0,-1}$ over ℂ, printed $K^M_2/2\oplus K^M_1/2$, shows 0. The drawer keeps the printed form.
- **Invariant factors in the cell** (`terms.invariant_factors`): where every summand is $\mathbb{Z}$ or $\mathbb{Z}/n$, some prime has two or more summands, and the
  invariant-factor form has fewer summands, the grid cell shows $\mathbb{Z}^r\oplus\mathbb{Z}/d_1\oplus\mathbb{Z}/d_2\oplus\cdots$ with $d_{i+1}\mid d_i$, as Toda's and
  Ravenel's tables write it (stem 23: $\mathbb{Z}/65520\oplus\mathbb{Z}/24\oplus\mathbb{Z}/2$). The drawer keeps the form by prime as "Value" and names the other in a row "In the grid". In the
  bundle: `cell_latex`, `cell_plain` (`ch`, `cpl` in the page data).
- **Localized values along links** carry their mark instead of "=": "∧₂: …". A vanishing is evaluated only where the terms know it (a resolved cell, a torsion group tensored with
  $\mathbb{Q}$); that $K^{(i)}_j(k)\otimes\mathbb{Q}$ vanishes for most $(i,j)$ is not in the data.
- **Words.** The classical, $C_2$ and étale atlases have no sheaves: a vanishing there is "zero (a vanishing statement)", not "zero sheaf".
- **Code**: `scripts/atlas/terms.py`; `finish`, `display_form`, `link_value` in `scripts/build_browser_data.py`; `shownExtras` and `REQ` in `web/site/grid-data.mjs`.

### 13.25 Citing, and Source / Reliability / Completeness

- **One citation format** (`web/assets/cite.js`): a BibTeX `@misc` with the authors and title from `CITATION.cff` (the bundle's `citation`), the object's title, its address in `\url{}` (`#`
  and `%` escaped), year and month of the build's commit, `version` and a `note` with the release ("unreleased" before the first tag) and the commit, and `urldate`; and
  the same as one line of text. The HTML carries the commit date as the access date (reproducible builds); `app.js` puts in the reader's today (`data-accessed`).
- **Where**: each item page, below the sources' BibTeX; About, for the atlas as a whole; the drawer's **Cite this cell** (collapsed, last): the cell by its group in TeX, base and atlas, its
  stable address (the sphere's own page, `?base=` unless the default base, `#cell=<id>`) and the key `spheres:<atlas>:<cell id>`. The drawer says that the sources come first.
- **Ids.** Item pages print the item's id in the breadcrumb line (`code.item-id`); `/tables/` prints each table's id; a table page gives each value row `id="cell-<cell id>"` and prints the cell id.
- **`atlas.json`** starts with `release` (null before the first tag), `commit` (`+dirty` as in the footer) and `built` (the commit date), then the data. The schema allows the three; the build writes them, never
  `data/atlas.yaml`.
- **"About these values"**, under the grid's legend (`dataBox()` in `web/site/about-values.mjs`), all from the data. *Reliability* is always visible; the other two are folded. *Source*: the tables with cells on the page and the range each covers, the number of results used, the
  works they cite (the first eight by year), and "↔" values. *Reliability*: the items by verification level, and who made the checks. *Completeness*: the cells in the range the grid shows first, by what is
  known (§13.43), per base and level; `app.js` shows the line of the base and level the grid shows.

### 13.26 The cells as data

A cell's value comes only after expansion, rules and transport. The build publishes that result as static files: no service, no key, nothing counted. This section is the specification of the data API.

- **Files** (`scripts/export_cells.py`): `/data/cells.json` with every atlas and `/data/<atlas-path>-cells.json` per atlas, with the same head and layout. Schema `schema/cells.schema.json`, published as
  `/data/cells.schema.json`.
- **Head**: `release`, `commit`, `built`, `format_version` (1; raised only when a field changes meaning or goes away), licence, citation, the URL of `atlas.json`, the atlases (bases with the
  default first, levels, index names, their file) and counts. Then the cells, one per line.
- **Cell**: `atlas`, `id` (as in `#cell=`), the group in TeX, indices and coordinates, `url` (default base and level; `?base=…&level=…` before the `#` for others).
  - `values`: every candidate as its source states it: `bases`, TeX and plain value, `localization`, `status`, `verification`, `conclusion`, `origin`, `via`, for a transport `root` and `chain`, `hypotheses`, `techniques`, `sources` with
    locators (a table cell's own, else its item's, then root's and via's), and `proofs_unchecked` where one of them is a preprint marked so (§13.42). `lean`: the theorem that proves the value, where the grid marks it as proved in Lean.
  - `shown`: per level and base what the grid shows: display form, `localization`, `whole_group`, `requires`, `read`, `printed`, and the `others` best first. `finitely_generated` (`rank`, `invariant_factors`, `order`) for a value on sections that is the whole group and a sum of copies of Z and Z/n.

  A cell without a value is left out.
- **Table**: `/data/cells.csv`, what `shown` has without the `others`, one line per cell, level and base; the columns are `CSV_COLUMNS` in `scripts/export_cells.py`.
- **Page** `/data/` (`web/content/data.md`). The grid modules under `/assets/data/` are internal.
- **Each page's raw data** (`scripts/export_pages.py`, schema `schema/page.schema.json`): `/data/<page path>.json`, with the build's head, `page`, `kind` and `references` (every work it cites, in full).
  - A sphere's page: a cells file of that sphere. An item's page: the item as in `atlas.json` and the cells with values resting on it (from it, first carried from it, or carried by a rule from it), each with those values only
    and their `index` among the cell's values. A technique's page: the technique and the items using it.
  - The list pages: `/maps/`, `/open/` with the open cells, `/refs/`, `/notes/`, `/corrections/` (also at the old name `/dissent/`), `/techniques/`, `/tools/others/` (also `/tools/`), `/tables/`, `/progress/`.
  - An atlas's page and `/` link the atlas's cells file, `/data/` all cells, `/lean/` `/lean/targets.json`, the Ext pages their files in `data/ext/`. The text pages (About, News, Conventions, Impressum, Privacy, Contribute, Submissions) have no JSON.
- **Buttons** at the end of `main` (`downloads()` in `web/site/frame.mjs`): "Download raw data [JSON]" and "Download PDF", which opens the print dialog (`assets/download.js`; hidden without JavaScript). There are no PDF files on the
  server (Konrad, 2026-12-07). The print layout has only the content, a grid wider than the paper scaled to 680 CSS px, and a line with the address, release, commit and licence.
  The JSON file is also in the page's head, `<link rel="alternate" type="application/json">`.
- **No MCP server and no write path for programs** (Konrad, 2026-12-07): reading is served by the files, writing goes through the form and its moderation.

### 13.27 Results resting on unaudited machine proofs

In December 2026 an unsigned Lean 4 project was released that claims resolution of singularities and semistable reduction in positive and mixed characteristic. Konrad (2026-12-07): what rests on these claims stays conditional and unverified until
human-written preprints and an audit of the Lean definitions and axioms exist. How such a source is entered:

- **Reference** `ResolutionLean2026` (`type: misc`, author `Anonymous`); its note says what was read and what is known only second hand. **Machine effort** `resolution_lean_2026` (§13.17), `status: announced`, `unconfirmed: true`, with the
  claimed statements, the Lean names, the pins and the rule above.
- **Note** `beyond_char_p_inverted_and_resolution_2026`: why the characteristic-$p$ cells that hold for $\mathbb{1}[1/p]$ invert $p$ (Röndigs–Spitzweck–Østvær's compatible pairs; Hopkins–Morel–Hoyois), that Bachmann–Hopkins
  remove the Hopkins–Morel part without resolution, and that no value rests on the release.
- **A value resting on it** has `status: conditional`, `conditional_on: [resolution_lean_2026]` and `verification.level: unverified`, and cites the Lean theorem it uses and every source that derives the value from it. It never
  replaces a value that holds (the resolver prefers proved over conditional, §2.2.1). None exists.
- `conditional_on` takes entry ids and effort ids (**E017**). An item conditional on an effort that is neither `in_mathlib` nor `project_complete` must be `unverified` (**E093**). The item's page links the effort's row, and the row lists the items
  under "Conditional on it".
- **Lifting the condition**: preprints and an audit move the effort to `project_complete`; the values then follow the usual path to `citation_checked`, reading the preprints at their locators.

### 13.28 The grid as a map: zoom and pan

- **One world, moved by a transform** (`web/assets/gridmap.js`). The table stays a table (screen readers, links, printing); the box around it (`.gridwrap.map`) hides its overflow and moves it by `translate(…) scale(…)`.
- **Input.** Drag moves and opens no cell; a swipe up or down at that edge of the grid scrolls the page; pinch and Ctrl + wheel zoom about the pointer; the plain wheel moves the grid and scrolls the page at the grid's edge; buttons "+", "−", "Whole grid", "Start"; keys: arrows, + and −, 0 for the whole grid.
- **Rulers.** Column and row numbers stay in view and thin out when zoomed out.
- **Zoomed out** (below half size) the cells are marks by status, each with a shape as well as a colour: proved full, in Lean darker, a zero by a vanishing rule pale with a line, a group known only in part striped, announced in bars, conditional the lower half, a conjecture a spot, open a frame. A key under the map names the marks it has.
- **Where it starts.** Zoom 1 at the bottom left, the smallest spheres and stems. A linked cell and a cell opened by click come into view left of the drawer, which lies over the map's right part; so does a cell reached with Tab.
- **Without JavaScript** the box scrolls, with the static table (§13.23). Printing shows the whole table, scaled to the paper.
- **Open** (`TODO.md`): drawing only the cells in view, the current view in the address, the plain table on a page `/<atlas>/table/`.

### 13.29 Completion at η, and base rules

- **Field** `localization: {kind: completion, at: ℓ, eta: true}`: the groups of the sphere completed at $\ell$ and $\eta$, $\pi_{s,w}(\mathbb{1}^\wedge_{\ell,\eta})$. Kind completion only (schema), motivic atlases only
  (**E038**: $\eta$ is a motivic class). Without `eta` a completion is the $\ell$-completion; there is no `eta: false`.
- **Not the ℓ-completion.** The two are different localizations everywhere (`same_localization`, `coefficients.loc_key`): never compared (W068, E060, E062); the atlas never computes the completion at
  $\eta$ of an integral group (`localize_nf` returns nothing); an integral vanishing rule says nothing about a $(\ell,\eta)$-complete value (E061 and **E094** skip it: that $0$ completes to $0$ at $\eta$ is not
  assumed); exponent rules are not checked against it (E069); it is not a value of the $\wedge_p$ view. It ranks below every $\ell$-complete value of its cell (`loc_rank`: integral, localized, completed at $\eta$).
- **Where they are one.** Hu–Kriz–Ormsby (2011, Theorem 1): in characteristic $0$ the $H\mathbb{F}_2$-nilpotent completion is the completion at $2$ and $\eta$, and it is the 2-completion when
  $\operatorname{cd}_2(k[i])<\infty$; Wilson–Østvær's Proposition 5.10 (arXiv 1601.06398v2, p. 14) says the same for the $\ell$-completion over any field of characteristic $\neq\ell$ with that cohomological dimension
  finite. The data says on which bases: the requirement `hko_eta_2`, satisfied by the property `hko_2` of $\mathbb{C}$, $\mathbb{R}$, number fields and $p$-adic fields (Hu–Kriz–Ormsby, Proposition 2 and Comment 1). The
  model uses it in one place only: a base rule at the $(2,\eta)$-complete level reads the 2-complete values of a source base that meets `hko_eta_2` as $(2,\eta)$-complete ones (`Atlas.eta_is_plain`,
  `HKO_REQUIREMENT`; `hko_eta_odd` for odd $\ell$, not in the data). Elsewhere a value completed at $\eta$ on such a base draws **W039** (write the $\ell$-completion there), so the identification is never silent.
- **Base rules** carry a value from one base of an atlas to another: rules of kind `base_change` with `from_base` (a base of the atlas), `base` (the target, with its `requires`), `localization` (a completion; required unless the rule carries integral values, below), an optional `where`
  (every cell without one), level `sections`.
  - At each cell of its region the rule reads the best value of the source base (`ranked`; a sheaf value only where its evaluation there is concrete) that can be brought to its localization: one at that localization;
    an integral concrete value, completed (`localize_nf`; never at $\eta$); and, at the $(\ell,\eta)$-level on a source base meeting `hko_eta_2`, an $\ell$-complete value or an integral one completed at $\ell$. Open and incomplete values are not read.
  - The value goes to every base of `base` other than the source base, unless the target holds the value read already or a value at that localization under at most the rule's `requires`. It has origin `transport`, the rule as `origin_id` and `via`, the
    item it was read from as `root`, status and verification the weaker of the value's and the rule's, the rule's localization, and the rule's `requires` as hypotheses (kept if it is carried on).
  - **Integral values** are carried only by a base rule with `integral: true` in place of a `localization`, where a source gives them. Its `where` names the range and its `citations` the source, at a locator. One range is open, in the motivic stable
    atlas: from an algebraically closed field of characteristic $0$ to such fields, $s\geq1$ and $w\geq-1$ (`INTEGRAL_BASE_CHANGE` in `model.py`). There $\pi_{s,w}(\mathbb{1})$ is the product of its $p$-completions, which are finite and do not depend on
    the field (Gant–Williams, arXiv 2510.10033v3, Corollary 3.2, Proposition 3.1 and p. 8). Outside it the groups may differ or are not compared: $s=0$; $w\leq-2$, where $H^{-s}(k;\mathbb{Z}(-w))$ is a summand; $\pi_{-1,-1}=k^\times$; positive
    characteristic. Such a rule reads integral values only, never a localized one, and none that names a group of the field ($\mathbf{K}^M_1/2$); the value arrives without a completion mark, and stands above a completed one of the same cell.
  - Base rules run in the transport passes, and the cycle guard applies. Groups only: a homotopy sheaf over one base is not one over another.
- **Validator.** **E095**: `from_base` missing or on a rule of another kind, a localization that is not a completion, a level other than sections, or a base carried to itself; `integral` outside the range above, without `where`, without a citation that was read at a locator, beside a localization, on or to a base not known to be algebraically closed of characteristic $0$, in another atlas, or on a rule of another kind (**E010** and **E024** for the source base as for any base).
  **W065** also where a target base has a value of its own at the rule's localization that differs from the one the rule reads (for integral values, a sheaf value of the target counts by its group over that base, and is not compared where the atlas does not know it); **W052** for a base rule with no cell in the window.
- **Display.** The mark ∧₂,η ("(2,η)-complete value: a group of the sphere completed at 2 and η, not the integral group and not in general the 2-complete one"); "(2,η)-complete" in item titles. A carried value shows ↔; the
  drawer names the base rule ("carried over from another atlas or base") and its hypotheses. A base rule's page says what it carries from where to which base, and lists the first cells it filled.
- **Lean, export.** Base rules and items completed at $\ell$ and $\eta$ have a statement where §5.7 gives one. The cells export repeats `eta: true` in the localization; `origin.id`, `via` and `chain` name base rules as they name map rules.
- **Sources**: `data/README.md`.

### 13.30 The signs of the atlases: rails and board

`web/lib/signs.mjs` draws the signs, the rails (the same bars beside the heading and the console of an explorer page) and the board; the key for readers is on `/conventions/#the-signs-of-the-atlases`.

- **The sign** says two facts, each by a shape, so that neither needs a colour. *Theory*: one bar per theory that the maps lead on to, motivic three, $C_2$ two, classical one; étale has dots, and the maps to it add no bar; the atlases of groups have a row of rings.
  *Kind*: unbroken bars for stable, bars in pieces for unstable; η-periodic is stable with one gap. The colours `--t-motivic`, `--t-c2`, `--t-classical`, `--t-etale` (contrast at least 5.7:1 on page and panel, light and dark) are for the
  bars only: text, borders and fills take the site's colours, so an atlas never looks like a status.
- **Where.** Beside the atlas's name wherever an atlas is a place to go, `aria-hidden`, since the name says the same.
- **The board.** The console's atlas buttons stand where the maps put them: theories from left to right, unstable over stable, η inverted left of motivic stable. The arrows are the recorded maps between neighbours; maps past a
  neighbour are on `/maps/` only. Below 46rem the board turns, theories downwards. An atlas without a place in `PLACE` comes after the others.
- **Light and dark.** The site follows the system; the button in the header switches (`assets/theme.js`, in the head before the stylesheet, sets `data-theme` on the root). The choice is in local storage only while it differs from
  the system's. Paper is always light. The logo keeps its own colours.

### 13.31 Long lists folded, the sections beside them

- **A line per item** (`foldRow` in `web/site/frame.mjs`): a `<details class="row">` whose summary is the item's heading with one fact beside it. No link stands in a summary, since it would navigate instead of opening. All of the text is in the page. The item's id sits
  on the hidden part, not on the summary: a link to it then opens the line, without JavaScript too.
- **"Open all"** above each list. On paper every line is open.
- **The sections beside the page** (`sided`): from 64rem the subnavigation (§13.22) stands left of the text, stays in view and marks the section one is in; narrower it is the row of buttons above the page. It has the page's own sections, by default from its
  `<h2>` (`sectionNav`); links to other pages stay in the row on top. So for the long text and list pages: `/ext/` and `/tools/` with all below them, `/open/`, `/lean/`, `/notes/` and the essays, `/maps/`, `/corrections/`,
  `/tables/`, `/techniques/`, `/progress/`, `/about/`, `/conventions/`, `/data/`, `/news/`, `/new-results/`, `/real-forms/`. On the Ext pages also buttons for the parts of the chart and some stems (`stems` in `page()`), not below 64rem. `/refs/` keeps its full width and three orders.
  The atlases, their entries, tables and stem pages have no list beside them.
- On `/maps/` only the exact sequences fold; notes and maps have pages (§13.50).

### 13.32 The LCARS frame of the site

Strong enough to be the site's own look, quiet enough for a reader who never saw Star Trek: no capitals beyond the small labels, no display font, no black ground in light mode (Konrad, 2026-12-16).

- **Top.** The site's name on an elbow that turns into a bar; the menu above it, under 79rem below it.
- **Menu and groups** (`GROUPS` in `web/site/frame.mjs`). Eleven entries: Atlases, Maps, Ext, Open problems, Lean, Tools, Notes, Corrections, References, Contribute, About. Techniques stands under Notes; Source tables under
  References; Other tools under Tools; Conventions, Data, Progress, New results and What's new under About; Submissions under Contribute (with the write path on). Each page of a group begins with a row of buttons naming its sisters.
- **Foot.** Version (to What's new), commit, source code, licences, Impressum, Privacy.
- **Panels.** On an item's page the key statement (`p.answer`) and the table of facts stand on a tinted ground with an edge in the colour of the atlas's theory (`data-theory` on `body`, `--edge`). Only these two.
- On paper none of this is drawn.

### 13.33 Exact sequences

A map rule speaks about one map. A fibration says that three maps in a row are exact.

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

- **Meaning.** Where `where` holds, the sequence is exact at the second group, at the third, and at the first one of the next round. The groups may lie in different atlases over the same bases. With a `localization`
  all values are brought to it first.
- **Forced values** (`scripts/atlas/sequences.py`). Both neighbours 0: the group is 0. A map $A\to B$ with a 0 before $A$ and a 0 after $B$, exact at both: an isomorphism, which carries a value into an empty cell, with origin
  `transport` and the sequence as `via`. Status and verification are the weakest of the value's, the zeros' and the sequence's. The maps between the atlases go first. Outside the window a group is known only if a
  vanishing rule says 0. Extensions are not derived.
- **Bounds** for a cell without a value, in its drawer ("By exactness"): a quotient of, a subgroup of, the order divides, the rank is at most; and the order itself where the other groups of a run between two zeros are known and finite.
- **Checks**, necessary conditions only. **E096**: three neighbouring groups that no exact sequence has (rank, order, exponent, number of generators at each prime), or a run between two zeros whose ranks or orders do
  not cancel. **E097**: the three groups over different bases, or a shift of an unknown parameter.
- Shown on `/maps/#sequences`. No Lean statement.
- **Data**: James's EHP sequence, integrally for odd $n$ and completed at 2 for every $n$, and the fibrations of §13.34 and §13.37.

### 13.34 The groups acting on spheres

$\operatorname{SU}(n)$, $\operatorname{SO}(n)$ and $\operatorname{Sp}(n)$ act transitively on spheres, and the fibration $G(n-1)\to G(n)\to S^{dn-1}$ ($d=1,2,4$ for $\operatorname{SO}$, $\operatorname{SU}$, $\operatorname{Sp}$) ties their
homotopy to that of the spheres. They stand under the heading "Groups acting on spheres"; the site's counts of "atlases of spheres" do not include them.

- **Kinds** `classical_su`, `classical_so`, `classical_sp`: target $n$ (the size of the matrices), source $i$, the group at the identity. One grid, $n$ against $i$. The windows go as far as the tables: degree 36 for $\operatorname{SU}(n)$, $n\le12$, and $\operatorname{Sp}(n)$, $n\le6$, partly only at 2; degree 36 for $\operatorname{SO}(n)$, $n\le37$, above degree 29 only in the rows $i\le n+13$ and, for $17\le n\le22$, $i<2(n-1)$ (at 2, $\pi_{28}(\operatorname{SO}(11))$ and $\pi_{29}(\operatorname{SO}(n))$, $7\le n\le14$, are open in the source).
- **Stable range.** $\pi_i(G(n))$ is Bott's group for $i<d(n+1)-2$.
- **Maps.** `evaluation` $A\mapsto Ae$ to $S^{dn-1}$, same $i$; `j_homomorphism` from $\pi_i(\operatorname{SO}(n))$ to $\pi_{i+n}(S^n)$; `covering` for $\operatorname{Sp}(1)\to\operatorname{SO}(3)$,
  $\operatorname{Sp}(2)\to\operatorname{SO}(5)$ and $\operatorname{SU}(4)\to\operatorname{SO}(6)$. A map kind may be defined for some cells only.
- **Direct sums across atlases.** A summand of a rule of kind `direct_sum` may name its `atlas`; without it, it is the rule's own: $\pi_i(\operatorname{SO}(8))$ is the sum of a cell of $\operatorname{SO}(7)$ and a cell of $S^7$. **E023** for an unknown atlas.
- **J.** Two map rules from Adams (1966), in the stable range $n\ge i+2$: one-to-one for $i\equiv0,1\pmod8$, onto for $i=1,3,7,11$. In the other degrees $i=4s-1$ the image is the summand of `adams_image_of_j_summand`.
- **Values at 2.** Where the literature gives 2-primary components only, they have `localization: {kind: completion, at: 2}`, never an integral value.
- **Values away from 2.** Where only the odd part is known, the item stands on the base `integral` with `localization: {kind: inversion, at: [2]}` (§13.41): all odd primes at once, so no base of its own. By Harris (1961, 1962), away from 2 and for all $i\ge2$,
  $\pi_i(\operatorname{SO}(2m+1))\cong\pi_i(\operatorname{Sp}(m))$ and $\pi_i(\operatorname{SO}(2m+2))\cong\pi_i(\operatorname{SO}(2m+1))\oplus\pi_i(S^{2m+1})$. From his splittings of $\operatorname{SU}(n)$ it follows by our own step, which he does not state (one common quotient $\operatorname{SU}(2m+1)/\operatorname{Sp}(m)=\operatorname{SU}(2m+2)/\operatorname{Sp}(m+1)$, and cancellation), that
  $\pi_i(\operatorname{SU}(2m+1))\oplus\pi_i(\operatorname{Sp}(m+1))\cong\pi_i(\operatorname{SU}(2m+2))\oplus\pi_i(\operatorname{Sp}(m))$.
  These are no map rules; `tests/test_harris_splittings.py` compares every cell where all terms are known.
- **$\operatorname{Sp}(2)$ at odd primes.** At $p\geq5$, $\pi_i(\operatorname{Sp}(2))\cong\pi_i(S^3)\oplus\pi_i(S^7)$ for all $i$ (Mimura–Toda 1964, p. 239). At 3 two exact sequences, with some products with $\beta_1(7)$, determine the orders in degrees 8 to 36: the one of the bundle over $S^7$,
  and one of our own with the groups of Toda's $Q_2^5$, the fibre of $S^5\to\Omega^2S^7$ (entry `sp2_degrees_30_to_36_integral`, `tests/test_sp2_odd_parts.py`).
- **$v_1$-periodic groups at 2** have no atlas and give no value: each is a summand of some later group, not of the one in its own degree. They are a check. The large cyclic group of the periodic group is a summand of $\pi_{4k-2}(\operatorname{Sp}(n))$ (`tests/test_symplectic_v1_periodic.py`) and
  of $\pi_{2k}(\operatorname{SU}(n))$, $k\geq n>2$ (`tests/test_su_v1_periodic.py`), wherever the atlas has the group. That is an observation, not a theorem.
- **Sources**: `data/README.md`.
- **Lean**: `lean/README.md`, "The groups in Lean".

### 13.35 Progress against a goal

`/progress/`, a page under About, says how far each atlas is (Konrad, 2026-12-17: the picture, and the goal of 128 stems).

- **Goals** (`GOALS` in `scripts/atlas/progress.py`, with the reason for each): a finite window per atlas, larger than the grid's: stems 0–128 for the classical stable and the $\eta$-periodic atlas, 0–64 for the classical unstable
  and the étale one, $0\le w\le s\le32$ for the motivic and the $C_2$-stable one, small spheres with stems 0–8 for the two unstable bigraded ones, degrees to 32 for $\operatorname{SU}$, $\operatorname{SO}$, $\operatorname{Sp}$. The other atlases of groups have no goal. The build expands the
  atlas to the goals a second time; `display` does not change.
- **What counts.** Each group once, by the best thing known: proved in Lean; wholly known (the integral group, proved in the literature, over every perfect field); partly known (some primes, some fields, a hypothesis, an
  unknown piece, announced); a trace (a bound); open. A value at 2 is never the whole group; a rational value alone is open. Left out: groups that are 0 for reasons of dimension, spheres of dimension 1,
  $\operatorname{SO}(2)$, and all but one of the copies of a stable group.
- **Picture**, an SVG made at build time: a bar per atlas, a column per stem filled by the share of its groups in each class; under it a line as far as there is no gap; on demand every group as a square. The bar of the stable stems is also on the home page.
- **Over time** only the number of statements proved in Lean, on `/news/` and `/progress/`. Its days are in `web/content/lean-history.json`, because the server builds without the whole git history; `scripts/lean_history.py` adds a line.
- **Data.** `/data/progress.json` has every cell of every goal as a letter (kind `progress`; `MEANING` in `progress.py`).

### 13.36 The stable groups: the row $n=\infty$

The stable groups (the unions over $n$) are a row of the atlases of §13.34, not atlases of their own.

- **Index.** $n=\infty$ is the integer `INFTY` ($10^6$) in `kinds.py`, above every window. So regions such as $i<n-1$ hold there without a case of their own, and an item whose region contains large $n$
  must be true for the stable group too. Outside Python the index is the string `"inf"` (bundle, `/data/`, addresses: `/so/#cell=inf_3`).
- **Maps.** `stabilization` from $G(n)$ to the row $\infty$, an isomorphism for $i<d(n+1)-2$ and onto at $i=d(n+1)-2$; `stable_j_homomorphism` from $\pi_i(\operatorname{SO})$ to $\pi^s_i$, the only map from the
  row $\infty$ to another atlas. The drawer lists maps within the atlas under "In this atlas"; the pictures of §13.55 leave them out.
- **Lean**: `lean/README.md`, "The groups in Lean".

### 13.37 The exceptional groups

`exceptional` has a row for each compact, simply connected exceptional group. Only $G_2$ acts transitively on a sphere, $S^6$; $F_4$ is here because $\operatorname{Spin}(9)\to F_4$ ties it to $\operatorname{SO}(9)$.

- **Index.** The rank $n$: $2$ for $G_2$, $4$ for $F_4$, $6,7,8$ for $E_6,E_7,E_8$; another rank is no cell. The rows are numbered without gaps (`group`) and headed by name: a kind may give `row_names`.
- **Maps.** `evaluation` $G_2\to S^6$; `inclusion` for $\operatorname{SU}(3)\to G_2$, $G_2\to\operatorname{Spin}(7)$ and $\operatorname{Spin}(9)\to F_4$, the last two read on $\operatorname{SO}$, which has the same groups for
  $i\geq2$. Each is defined for one $n$.
- **Sequences** (§13.33): $\operatorname{SU}(3)\to G_2\to S^6$ and $G_2\to\operatorname{Spin}(7)\to S^7$. The fibration over $F_4/\operatorname{Spin}(9)$, the octonionic projective plane, is not entered: the plane has no atlas.
- **Sources**: `data/README.md`.
- **Lean**: `lean/README.md`, "The groups in Lean".
- **Site.** The table pages of all atlases of Lie groups have the group as row and the degree $i$ as column, not the stem $i-n$, which means nothing there.

### 13.38 The steps of a computation

- **Layers.** Ext table → differentials → E∞ → extensions → group. The first three are no atlases of homotopy groups: they have pages under the heading "How the groups are computed" and are not counted as atlases. Plan and what is left:
  `research/ext-and-spectra-plan.md`; how each table was made: `data/ext/README.md`.
- **Ext table.** One item per table: base, prime, range, program, sources, verification. Its classes are in a generated file in `data/ext/`, each with degree $(s,f,w)$, the power of τ that kills it, name and products. Outside the range nothing is claimed.
  Ext over the sub-Hopf algebras $A(1)$ and $A(2)$, classical and over ℂ, are tables of the same kind: the $E_2$ pages of ko, tmf and their motivic forms (§13.40).
- **Bases.** Classical, ℂ, the cofibre of τ, ℝ and $C_2$ (§13.58) and the odd primes (§13.47). ℝ comes before $BP_*BP$ (Konrad, 2026-12-21).
- **Maps.** τ = 1 from ℂ to classical; the copy of the classical table in $s+f=2w$; the restriction from $A$ to $A(1)$ and $A(2)$. The build checks each on the whole common range.
- **Bound.** At the prime 2 the order of a stem is at most 2 to the number of its classes, where the spectral sequence converges (cited). A value that is larger is an error (**E103**). The bound is shown on cells without a value and used only in the stems
  a table has completely (`complete_to_stem` in the file). E103 takes its numbers from the large table: classically the classes left after d₂, from stem 91 on the bounds below; over ℂ all classes in the weight.
- **The tables**, how they are made, what they hold and how they are checked: `data/ext/README.md`, "What the tables hold".
- **Programs.** `/tools/#our-program` (`cmot`), `/tools/#algebraic-novikov` (`algnov`), `/tools/#odd-primes` (`oddnov`) and `/tools/#unstable` (`unadams`); the first two with the measured cost from `data/ext/cmot-timing.json` and `algnov-timing.json`; the general method is at `/ext/#method`.
- **Pages.** `/ext/`, `/ext/classical/`, `/ext/motivic-c/`, `/ext/mod-tau/`, `/ext/large/`, `/ext/motivic-r/`, `/ext/c2/`, `/ext/c2/tables/`, `/ext/odd/`, and a section on the page of every stem that has a bound. The two charts are drawn from the large table up to stem 95, in three
  parts, and link each class to its line below; the text says everything the chart shows. Over ℂ an $h_1$-tower of classes killed by τ is an arrow at its first class. The classical chart shows Adams's edge as grey steps (`edgeStem`). The tables to $t\le60$ of `scripts/tables/ext_motivic.py` are an independent check, for E103 and as downloads.
- **What follows from the cofibre of τ.** The rules and their proofs, ours and unrefereed: `research/tau-multiples.md` (differentials on τ-multiples), `research/hidden-extensions.md`, `research/stems-procedure.md`, `research/tau-extensions.md`.
- **Over ℂ to stem 40** `/ext/motivic-c/` has the whole Adams spectral sequence: the differentials and hidden extensions of two published tables, the fate of every class, and the groups. The page says what is printed and what follows by our computation. The build fails if a
  group differs from the atlas; a value that is only rational does not count. A class can be left in some of its weights only (`stays_partly` in the file). `tests/test_ext_motivic_c_adams.py` compares the orders also with the exact sequence that ties the stems to the homotopy of the cofibre of τ, which another program computes.
  Where the atlas has no other value, these groups are entered, completed at 2, as conclusions of the atlas.
- **Differentials and extensions** of the sphere that enter the atlas are items with `status`, `verification` and a locator; a hidden extension is a relation (§13.39).
- **Wording.** "Proved in Lean" on an Ext table speaks about Ext, not about homotopy groups; the page says so.
- **Charts.** Tables are transcribed, charts are not read. Where a source has charts only, look first for the data behind them.

### 13.39 Elements and relations

The atlas names the elements of its groups: Toda's $\eta_n$, $\nu'$, $\bar\mu$, Isaksen's names over ℂ. Checks: `scripts/atlas/checks_elements.py`; plan: `research/ext-and-spectra-plan.md`.

- **Element tables** (`element_tables`): one item per source table, one verification, many rows (`elements`). A row has `name` (LaTeX, as in the source), `aliases` (its names in other sources), its cell (`target`, `source`), its `order` (an integer,
  or `infinite`), its Adams `filtration` where the source gives it, `detected_by` (a class of the Ext table named in `ext`), and optionally `suspends_to`, `hopf_invariant`, `called` (§13.53), a `note` and its own `citations`. An element table adds no value to a cell; the build checks the
  cells' values against it.
- **Bases.** Rows marked `basis` are a basis of their cell: the cell is the direct sum of the cyclic groups they generate. Then the orders give the value (**E098**), checked against an integral, concrete value over the table's base, or for a table completed
  at $p$ against the $p$-completion of that value.
- **Detecting classes.** In a stable atlas (classical, motivic) an element detected by an Ext class sits in that class's stem, filtration and weight (**E099**, also for an Ext table that does not exist).
- **Names.** Per atlas; one name (or alias) names one cell (**E102**); in the atlases of Lie groups, one cell per group, as $\operatorname{SU}(3)$ and $\operatorname{SU}(4)$ share names. Two sources may list the same element: both rows stay, and the later source is shown.
- **Relations** (`relations`): `kind` `product` (`of` two factors, composition or the product in $\pi_*$), `toda_bracket` (`of` three entries; `equals` an element of the bracket, `indeterminacy` in LaTeX) or `hidden_extension` (`of` = (by, from), by an element or
  `2`); `equals` an element or `0`. Each with `status`, `verification` and a locator. **E100** for a name that no element table of the atlas has; **E101** when the degrees do not add up (a bracket lies one stem above the sum; stems in the classical atlases,
  stem and weight in the motivic and $C_2$ stable ones), or a product's filtration is below the sum of its factors'.
- **Realization and τ.** In `motivic_stable`, `realizes_to` is the complex realization of an element: `0`, or a combination of elements of `classical_stable`, written like `suspends_to` (**E100**, **E101**). An element over ℂ has one row, in the highest weight in which it exists. If a basis element
  realizes to a basis element, its multiples $\tau^kx$ belong to the bases of the lower weights; if it realizes to a multiple of one or to `0`, they do not. The exception is an element that realizes to `0` although τ does not kill it: `tau_torsion` is the least $k$ with $\tau^kx=0$, and the multiples below it belong to the bases too. The multiples by τ of an element have the order of the element it realizes to, where that is smaller: $\{\tau g^2\}$ in stem 40 has order 8, $\bar\kappa^2$ has order 4. **E101** if the row is no basis element, if the element does not realize to `0`, if the atlas has no realization, or if $\tau^{k-1}x$ lies in a weight $\leq\frac12s+1$, where realization is injective. The rule for elements that realize to a multiple or to `0` holds to stem 40, where the test below compares every weight with the last page; it is no theorem. If $x$ realizes to $2z$ and $z$ first exists two or more weights lower, $\tau x$ is a basis element in between; if $x$ realizes to `0`, $\tau x$ can be a multiple of another generator. So beyond stem 40 each such row needs its multiples by τ determined, and the test extended. **E098** compares the bases, these multiples included, in every weight of the window with the cell's integral value and with its values
  completed at the same prime. Tables: `c_motivic_elements_to_20`, `c_motivic_elements_21_to_30` and `c_motivic_elements_31_to_40`, completed at 2; `tests/test_c_motivic_elements.py` compares them also with the last page of the Adams spectral sequence and its hidden extensions by 2 and τ, in every weight.
- **Over ℝ** there is no $\tau$ in $\pi_{0,-1}$, and $\rho$ lowers stem and weight by one. So each cell has rows of its own, and no row speaks for another weight. Table: `r_motivic_elements_mw_0_to_3`.
- **Site**: §13.52 and §13.53. The drawer of a cell over ℂ or ℝ names its generators, completed at 2. Not there: pages of elements and of relations per atlas, a file of elements in `/data/` beside the cells.

### 13.40 Spectra

The atlases of spectra other than the sphere stand under a heading of their own, "Spectra" (Konrad, 2026-12-21). They are not counted among the atlases of spheres. Plan: `research/ext-and-spectra-plan.md` §7; what was read: `research/spectra-reading.md`.

- **`classical_spectra`**: $\pi_k(E)$, one row per spectrum: ko, ku, tmf, and the $K(1)$-local sphere at 2, 3, 5 and 7. The target index `e` is the number of the spectrum in `kinds.SPECTRA` (1 ko, 2 ku, 3 tmf, $100+p$ the $K(1)$-local sphere at $p$). The numbers are part of the addresses and stay as they are. The window is $-18\leq k\leq191$: one period of tmf at the prime 2, and in the negative degrees two of KO.
- **ko and ku** are integral families over all degrees $k\geq0$, and rules for the zeros.
- **tmf** is the connective spectrum. It has three tables. `tmf_two_primary` and `tmf_three_primary` are the groups of the completed spectra, written out from the theorems and the table of the $B$-power torsion of Bruner–Rognes, never from a chart, with the generators under the names of the book. `tmf_integral` puts the two together and is marked as concluded here (§13.43): the groups are finitely generated and have no torsion at $p\geq5$. `tests/test_classical_spectra.py` compares the ranks with the dimensions of the spaces of modular forms, the parts with the sum, and the torsion with its self-duality.
- **The $K(1)$-local sphere** $L_{K(1)}\mathbb{S}$ is not $L_{E(1)}\mathbb{S}$, which is not in the atlas: in degrees $0,-1,-2$ the first has $\mathbb{Z}_p$ (at 2 also $\mathbb{Z}/2$), $\mathbb{Z}_p$, $0$ and the second $\mathbb{Z}_{(p)}$ (at 2 also $\mathbb{Z}/2$), $0$, $\mathbb{Q}/\mathbb{Z}_{(p)}$. The other groups agree. The values are
  families over all degrees, negative ones too, and those at odd primes families over $p$; the infinite groups are the table `k1_free_degrees`. They stand over the base `integral` without a localization, since the spectrum is $p$-complete itself: `kinds.complete_at` gives the prime, and E035 allows $\mathbb{Z}_p$ there. The tests compute the orders again from the fibre sequence with $\psi^r-1$ on KO.
- **Maps.** One map kind per unit map (`unit_ko`, `unit_ku`, `unit_tmf`, `unit_k1_p`), because a map kind has one target per atlas; `complexification` (ko → ku) and `tmf_to_ko` stay within the atlas and are defined on one row. Every map rule has a source. The rules of a unit map say where it is an isomorphism, onto, split onto or not zero. The last gives a constraint, that the stem is not zero there, and never a value. The unit map to $L_{K(1)}\mathbb{S}$ is split onto in degrees $k\geq2$, and $k\geq1$ at odd primes: its target is the $v_1$-periodic part of the stem. The page of a stem $k\geq2$ names that part at 2, 3, 5 and 7 (`groups.mjs: periodicHtml`; Konrad, 2026-12-27).
- **Lean.** ko, ku and the $K(1)$-local sphere are defined (§5.1.1); the rule `spectra_connective` is stated for ko and ku only and says so. tmf has no definition in Lean, so its items have no statement (category `spectrum`).
- **The site.** The console has a row "Spectra" under the groups; the sign is that of the stable spheres. Names of rows are in small letters everywhere, since KO, KU and TMF are other spectra. `signs.isSphereAtlas` says which atlases the site counts as atlases of spheres.
- **Over a field**: §13.62. Not built: the covers. Those of KGL are shifts of kgl, so a rule; for KQ rows or pages is open (K3).

### 13.41 Primes inverted: the bases `p_geq_5`, `p_geq_7` and `p_geq_11`

These bases hold all primes $p\geq5$ (or $\geq7$, $\geq11$) at once, so that the tables of Mimura–Toda (1970) enter as printed.

- **Field.** `localization: {kind: inversion, at: [2, 3]}`: the groups tensored with $\mathbb{Z}[1/6]$, which keeps the $p$-primary components for $p\geq5$. `at` is a list of distinct primes in increasing order (schema `inverted_primes`; otherwise E034). On a base or an
  item; not on a map rule or implication (E081).
- **Values.** Written as the localized group: a free summand $\mathbb{Z}[1/6]$ is `Z` (as $\mathbb{Z}[1/p]$ with the characteristic inverted), the torsion the sum of the printed rows, $\pi_{26}(E_6)\otimes\mathbb{Z}[1/6]=$ `Z/5 + Z/7 + Z/13`.
  **E047**: torsion of order divisible by an inverted prime; `Z_p` and `Q` are E035 and E036.
- **Bases.** `p_geq_5` (label "primes ≥ 5 together (2 and 3 inverted)", button "p ≥ 5"), `p_geq_7` (`at: [2, 3, 5]`, ⊗ ℤ[1/30]) and `p_geq_11` (`at: [2, 3, 5, 7]`, ⊗ ℤ[1/210], button "p ≥ 11") in the atlas `exceptional`; like `three_primary` not specializations of `integral`, so no map
  evaluates there and no rule carries a value to them. Another set of inverted primes is one more base and a button label in `web/site/console.mjs`.
- **Comparison.** `localize_nf` brings an integral value to it (`terms.invert`: the rank stays, torsion at the inverted primes vanishes), for W068 on a shared base. Because a localized base shares no base with `integral`, **W049** compares each value on a localized
  base (`two_primary`, `three_primary`, `p_geq_5`, `p_geq_7`, `p_geq_11`) with the explicit integral values of the same cell, the integral one localized first: `Z/720 + Z/6` agrees with `Z/5`.
- **Grid.** The mark is `[1/6]` (the product of the inverted primes), with the words "value with 2 and 3 inverted (⊗ ℤ[1/6])"; the view [1/char] does not count it as its own (`markMatches`), and the wild guesses do not rest on it. In the
  export `at` may be such a list.
- **Lean.** In the atlases of finitely generated groups (`LOCALIZED_KINDS`), the cell tensored with `Localization.Away (N : ℤ)`, $N$ the product of the inverted primes; `Z` is that ring, `Z/n` for $n$ prime to $N$ is `ZMod n` (`ctx.loc = ("inversion", N)`). Elsewhere no statement.
- **Sources**: `data/README.md`.

### 13.42 Recent preprints whose proofs were not checked

- **Field.** `proofs_unchecked: true` on a reference: a recent preprint, not refereed, whose author stands behind the proofs (unlike §13.27; for papers of a language model see the third point). Its results keep their `status` (Konrad, 2026-12-22). The field says nothing about the statements, which are read at their
  locators as always. So for Du 2026 (arXiv 2612.28733; written with the help of ChatGPT, the author takes responsibility) and Asok–Bachmann–Hopkins's survey (arXiv 2607.26190; theorems announced with sketches, its map rule `announced`).
- **Pages.** An entry, family, table or rule that cites such a work says "… is a recent preprint; its proofs were not checked here"; so do a map rule on its page and an entry of `/corrections/`; `/refs/` has a badge. For a work of the type `article` the line and the badge say only that the proofs were not checked here. The drawer does not repeat it.
- **Papers written by a language model that no person signs for** (the collection `openai/math`; Konrad, 2026-12-27). What has a Lean proof there counts as true, exactly as far as the Lean statement goes; the sources say that the proof is a machine proof. The rest is treated
  like a recent preprint: the reference has the field, author `OpenAI`, and a link to a fixed commit. A problem that only such a paper claims to settle keeps its status; the claim is a step of the history that begins with "claimed", and the statement names it.
- **Removal**, when the proofs are checked here or the paper is refereed.

### 13.43 The atlas's own conclusions, and what the pages say of a value

- **`conclusion: atlas`** on an entry, family or table: no source read here states the value (of an open item: the bound); the atlas concludes it from the results it cites, and the statement or sketch gives the argument. `status` stays the state of the mathematics (`proved`). A routine step from a
  stated result (an index translation, a sum of listed summands, a specialization) does not make a value the atlas's conclusion.
- **The mark** is **"concluded here"**: the badge, the drawer, the cell's label, the group and stem pages, the item's answer line and description. In the grid such a value has **∴** instead of ✓, and the status filter tells it apart (`?status=own`; `proved` means all three
  kinds: in Lean, in the literature, here). Where another source of the cell states the same value, that one counts (`concludedHere` in `grid-core.js`); a Lean proof stands above both. The cells files carry `conclusion: "atlas"`. A correction settled by our argument
  alone (`resolution.basis: atlas`, §13.14) has the same words.
- **Counts "with a value"** count the groups whose whole integral value is shown over some base. A localized value and a value with an unknown part count as "known in part"; an open group counts as open, also with a bound; a group known only rationally as that. The cards,
  the sentence above a grid and "About these values" give counts that add up to each other.
- **An open item with bounds** is described as "Partly known: …", never "Open: …" before the theorem it states; "Partly known (concluded here): …"
  with `conclusion: atlas`, which is then about the bound (§2.3.3).

### 13.44 The explainer

- **One page**, `/ext/explainer/`, labelled "In plain words": what the spectral sequences are, in plain mathematical language, and how the programs are connected to Lean. It stands above the published tables, the atlas's programs and Lean, so the three can be weighed against each other
  there. The ledes of `/ext/`, `/tools/` and `/lean/` and the Adams section of every stem page link it.
- **What it covers.** Pages, differentials and E∞, so that the number of surviving classes gives the order but not the group, and a count with differentials unknown only a bound; the classical and the motivic Adams spectral sequence; the cofibre of τ and what the step back to the sphere does not force (`research/stems-beyond-90.md` §4); one worked stem, 126.
- **The three kinds of claim** are named as what they are: a published value with a locator, a table from an unreviewed program of the atlas, a Lean proof. The page says what a bridge between programs and Lean needs (a formal statement, a certificate, a checker) and names what is
  built: the certificates from a Python program and the resolution of `cmot` for stem + filtration ≤ 30, checked in Lean (`MotivicBitExt.lean`). It promises no roadmap.
- **Numbers** come from the tables (`web/site/ext.mjs`), never from prose; the build fails if stem 126 loses its bound or gains a value.

### 13.45 The first unknown stable stem

`/first-unknown-stable-stem/`, "What is the first unknown stable stem?", answers the question people type into a search engine: the published table (stem 84), what the atlas has for stem 84, the first gap of the atlas, the stems after 90 that are
conclusions of the atlas (`classical_stable_pi_91_lwx` and the entries after it), and the first stem with only a bound and without one. The build fails when the data no longer agree with the stems the prose names. Linked from
the list of stems on `/classical-stable/`, the pages of the stems from 84 to 95 and `/open/`.

`/orders-of-stable-stems/` lists the order of every stem whose group the atlas has, factorized, and as one line to copy up to the first gap; its text says where OEIS A048648 differs (stems 70 and 71; `tests/test_stem_orders_oeis.py`).

The ranges for the 2-primary orders of the stems 91 to 173 (`data/ext/stem-ranges-lwx-2.json`, `/ext/large/#ranges`, the pages of the stems) are counted from the published data set of Lin, Wang and Xu by `scripts/tables/ext_published_ranges.py`, with two differentials settled from
Isaksen–Wang–Xu (stems 92 and 109), permanent cycles from $\theta_6$ and $\eta_7$, and fourteen permanent cycles, nine differentials and twelve classes that are not hit, from arguments of ours that nobody has refereed (stems 94 to 103, 105 to 108, 112 to 117, 119 to 121, 124 to 129); the lower ends come from the image of J and the image in tmf
(`research/stem-bounds.md` §6, `research/stems-push.md` §§11 to 14, 18 and 22). A conclusion of the atlas like the bounds of §13.38, and no cells of a table.

### 13.46 Values and tables computed only here

- **A value** that only the atlas's own programs have computed may be published, with an indication that it was computed here and not checked against the literature (Konrad, 2026-12-23): weaker than a value from a preprint and better than none. It is never
  `citation_checked`, which says that a cited statement was read. No such value exists; its mark (schema, pages, export) is built with the first one. A conclusion drawn from published tables, such as stem 84, is not of this kind.
- **"computation by the atlas"**: one of our own programs computed the table. It stands under the heading of every page with such a table: `/ext/classical/`, `/ext/motivic-c/`, `/ext/large/`, `/ext/mod-tau/` and below, `/ext/odd/` and below. A mark for a single value takes
  the same words.
- **"Lean-verified computation by the atlas"**: Lean has checked the result as well, always with the range beside the label: Ext over ℂ, classical Ext and the $E_2$ page of the cofibre of τ, each for $t\le30$ (`LEAN_TO` in `web/lib/ext.mjs`). In the lists
  each class in the range has the mark "Lean"; `web/test/ext.test.mjs` compares these classes with the places in the theorems. The theorems give the number of classes in a place, and over ℂ their τ-torsion, not names, weights, products or differentials, and
  the page says so. The page of a stable stem says which of its classes Lean has checked, and that this does not prove the group.
- **Kernel or compiled.** The second label may also stand on a run of our proved checker as a compiled program (`research/verified-programs.md` §8); then the page names it as one. "Proved in Lean" stays for what the kernel checked. No compiled run exists.
- `/ext/#labels` explains these two and "concluded here" (§13.43), which stays for an argument of ours.

### 13.47 The odd primes

- **What.** The $E_2$ term of the Adams–Novikov spectral sequence of the sphere at the primes 3 to 23, computed by the atlas's program `oddnov`: `/ext/odd/` and one page for each prime. At an odd prime the motivic $E_2$ page over ℂ is the classical one with τ adjoined, so there is
  no motivic page. The mathematics and the checks: `research/odd-primes.md`.
- **Range.** Per prime what one run reaches; `complete_to_stem` and `program_run` in the file say what was done and what it cost. Outside nothing is claimed.
- **The tables**, how they are made, what they hold and how they are checked: `data/ext/README.md`, "What the tables hold".
- **Groups.** The table is Ext, not homotopy. What is left in a stem is shown as an order only as far as the differentials are published (stem 108 at 3, 404 at 5, below $(p^2+p)q$ for $p\ge7$); at 3 it is shown as an upper bound to stem 158. No value of the atlas rests on it.
- **Known before.** Each page says to which stem the groups are published and by whom, and claims nothing as new but the range beyond.
- **The program**: `/tools/#odd-primes`; its cost: `/tools/speed/#odd-cost`.
- **Checks.** `tests/test_odd_prime_tables.py`: line 2 against the theorem, the products against each other, and the $p$-parts of the atlas's stable stems at 3 and 5.

### 13.48 The atlas says "we"

Like a research paper, the atlas speaks of itself as "we": Konrad and Claude, or the readers and the authors (Konrad, 2026-12-23). No "I" for Konrad on the site, except in the passage at the top of `/about/` on who does what, in words Konrad approved. The sentences a contributor
ticks in the form ("I agree …") keep theirs: there the reader speaks.

### 13.49 What a reference says of itself

- Three optional fields, shown on `/refs/` in this order: **`contains`** (statements the atlas uses, with their numbers), **`notation`** (the work's conventions in the atlas's terms) and **`read`** (version and pages, or "Not read"). `note` is for a remark that fits none
  of them. Whose copy it was, hashes, text layers, dates of receipt and the origin of a DOI belong in `docs/VERIFICATION.md`; `tests/test_references.py` refuses them here.
- **Published versions.** `venue`, `volume`, `pages`, `year` and `doi` are those of the published version where there is one; `read` says which version was read, and that the published one was not compared if it was not. The id keeps the year it was given.
- **The count of papers read** on `/`, `/about/` and `/refs/` is not a count of papers read in full: the first reading looked only for statements, not for proofs, and most papers were read in part.
- **`/data/spheres.bib`** has every reference as BibTeX.

### 13.50 Long pages split

- A page answers its question on the first screen. A list of more than about 40 long items keeps a line per item and gives each item, or each group of items, a page of its own. A drawer is for detail of one item.
- **Addresses stay.** An anchor that existed still arrives: either the line with the old id stays on the page and links on, or the page names the old anchors by their beginning in `<template id="moved" data-moved>` and `web/assets/download.js`
  forwards. Without JavaScript the reader lands on the old page, which links the new one. An item that leaves the data because another replaces it gets a line in `web/site/pages/retired.mjs`: its address forwards to the new item, a cell's anchor included.
- **So built**: `/lean/` (with `/lean/definitions/` and `/lean/elsewhere/`); `/corrections/` with a page per entry; `/refs/` with a page per work, `/refs/<id>/`; `/open/` with `/open/groups/` and `/open/solved/`; `/tools/` with `/tools/speed/`; `/notes/` with
  `/notes/<id>/`; `/maps/` with `/maps/<id>/`, its rules at `#rule-<id>` (`/maps/` forwards `#rule-…` and `#rules-…`).
- An atlas has a page `/lean/statements/<atlas>/` where two of its items have a statement (`hasLeanPage`). Otherwise `/lean/statements/` has a line for it, with what is stated and why the rest is not, and the page's address forwards there.
- Citations link the line, `/refs/#ref-<id>`: who follows one wants the work and its link. A work with fewer than 40 words of ours and fewer than 5 citing items has a page that is `noindex, follow`.

### 13.51 The drawings beside the headings

One faint drawing per area of the site and no mark beside a heading (Konrad, 2026-12-23: "The faint backdrops make sense, they don't distract, but those globey logos are useless distractions").

- **Where.** On ten pages (`BACKDROPS` in `web/site/frame.mjs`): `/ext/`, `/open/`, `/lean/`, `/tools/`, `/techniques/`, `/notes/`, `/corrections/`, `/refs/`, `/contribute/`, `/about/`. Not on `/` and `/maps/`, whose heads are full, and not on the
  pages below an area.
- **What.** One motif for one area, listed for readers on `/conventions/#the-drawings-beside-the-headings`. None stands for a value or a status.
- **Why these**, what was tried and dropped, and how they are drawn: the head of `web/lib/backdrops.mjs`.
- **How it is shown.** As a CSS mask over the brand colour, so one file serves light and dark (`web/assets/style/23-backdrops.css`). It begins where the introduction ends and fades towards it. None below 64rem (75rem on a narrow page or one with
  its sections on the left), on paper, or with forced colours. Without script and `aria-hidden`; it does not move.

### 13.52 The stable stems: generators, products, reasons

- **The tables**, how they are made, what they hold and how they are checked: `data/ext/README.md`, "What the tables hold".
- **No gap is read as a zero.** The file of the cofibre leaves $h_1$-towers out. A class whose image is not in it gets its differential from the tower or by Leibniz, or the program stops.
- **At odd primes.** The image of J by its formula, and the rest from `adams-novikov-P.json`.
- **Read in sources**, what a computation cannot give or does not show: the names, which are a convention; which element of a class a name means; products hidden in Ext ($\eta\rho$, $\sigma\mu$, …); that no extension by 2 is hidden. Element tables
  `stable_elements_to_20` and `stable_elements_21_to_28`, and relations, most from Toda 1962, p. 189 and Theorem 14.1.
- **Compared**, so that a slip in a transcription or in a program fails a test: `tests/test_low_stems.py` (the groups, the order, class and filtration of every generator, and Toda's products by powers of η and ν where the classes show them) and `tests/test_stable_elements_30.py` (the orders).
- **Basis.** In stem 8 we take $\eta\sigma$ and $\varepsilon$, as each is a product or a class of its own; Toda takes $\bar\nu$ and $\varepsilon$.
- **Site.** The section "Generators" on the page of a stem (`web/site/elements.mjs`): element, order, Adams class, what it is; the products that land in the stem, those that are zero, and where its generators lead. The notes `two_primary_outside_j_to_stem_20` and
  `two_primary_outside_j_21_to_28` say what the image of J leaves at 2.
- **Reasons from stem 30 on.** To stem 92, without 85 and 86, a note `two_primary_outside_j_…` goes through its stems one by one: the group outside the image of J and the family $\mu$, each generator of the table, and what kind of reason it has: a product, a Toda bracket, an image in
  $\mathrm{tmf}$, a hidden extension. Where no source gives one, the note says that we know only the Adams spectral sequence. Two notes follow one reason through the stems from 61 to 90, the brackets $\langle x,2,\theta_5\rangle$ and what $\mathrm{tmf}$ sees. A third, `two_primary_small_complexes_63_to_92`, says how the tables of Lin, Wang and Xu give brackets through complexes with few cells. `tests/test_two_primary_notes.py`
  compares every group and element in them with the atlas and with the groups of $\mathrm{tmf}$. From stem 81 on it also checks the stem of the brackets and products and the filtration of the products. An image of order $2^k$ in $\mathrm{tmf}$ is only used for a lower bound of the order.
- **One copy.** The drawer of a cell and the page of Toda's table take their line of generators from the element tables.

### 13.53 The unstable groups: generators

- **Sources**: `data/README.md`.
- **On the page of a sphere** the generators at 2 are open, those at each odd prime folded; a link to an anchor in a folded part opens it.
- **`left_out`.** Where the group, and with it the choice of generators, is not known to us, the element table names the cell (a stem `k` with its spheres `n`; at 3, in the stems 80 to 92, the spheres below the stable range). Such a cell has no elements (**E106**), and the page of the sphere names these stems.
- **Fields.** `suspends_to` is the suspension: an element, an integer times one, a sum of these, or `0` (**E100** for an unknown name, **E101** if it does not lie one sphere up). An element that is itself a sum has its name in parentheses. `hopf_invariant` is what the source states, up to
  sign; one that it does not state is left empty, not computed.
- **Read, then checked.** No program of ours computes unstable groups, so the source is the base here, unlike in §13.52. The check is the exact sequence of $E$, $H$ and $\Delta$ at 2: the suspensions determine the order of $\pi_{n+k+1}(S^{2n+1})$ for every $n$, and this has to be the order in the
  same table. A second test is the rule $E(\alpha\circ\beta)=E\alpha\circ E\beta$. Measured on the stems 1 to 19, 616 of 711 changed suspensions fail the tests; the others change only which of several elements has the image, which the orders do not show. The orders are also compared
  with the values of the atlas, and on the first stable sphere with `data/ext/low-stems-2.json`. At odd primes: `tests/test_unstable_elements_odd.py`.
- **Two names for one element.** The unstable tables end in stable elements with the names of their sources. To stem 28 each is matched with a generator of §13.52: an equal one is an alias; one that agrees only up to other elements stands in the field `called`, `{name, up_to}`, and
  the page of the sphere writes ≡. The build stops at a name below stem 30 that is not matched. In the stems 30 to 32 all are matched. For $\overline{\nu\bar\kappa}$ and $\bar{\bar\sigma}$ in stem 32 this is an
  argument of ours, up to elements of higher filtration: they come from $S^{10}$ and $S^{14}$, and the lambda algebra bounds the Adams filtration of what comes from there, so the first is detected by $q$ and the second by $d_1$. The leading words agree with it: $q$ begins with $\lambda_9$ times $h_2g$ and $d_1$ with $\lambda_{13}$ times $c_1$, as the Hopf invariants $\nu_{19}\bar\kappa_{22}$ and $\bar\sigma_{27}$ in the source suggest (`tests/test_stem_32_names.py`). The $\eta_4$ of Miyauchi and Mukai lies in stem 32 and is called $\eta_5$ on the pages, since our $\eta_4$ lies in stem 16.
- **At 3 after the stem 79**, where Toda's tables end, the generators are our conclusion from two theorems: for $k<2n$ the group of an odd sphere $S^n$ is stable at 3 (Toda 2003, (2.1.7)), and an even sphere splits. So the table for the stems 80 to 92 has the spheres $S^n$ with $2n>k$, $n$ odd, or
  $2(n-1)>k$, $n$ even; the test compares its range with this condition.
- **Choices.** Several suspensions in the later stems are known only up to other elements; the note of the element says up to which. $\eta^{*\prime}$ and $\eta^*_{16}$ are chosen in their brackets so that no summand $\sigma\mu$ appears in their suspensions.
- **One value of our own.** $E(\eta_2\varepsilon')=0$: Toda leaves it open up to $\eta_3^2\mu_5$, and the note of the element has our argument.
- **`boundary` and `composites`**, in `unstable_elements_stems_1_to_7` only: the map $\Delta\colon\pi_{i+2}(S^{2n+1})\to\pi_i(S^n)$ on each generator `of`, and the composite of two elements (`of`, the second one first), each with a `locator` in the first source of the table and up to sign. An element that the tables do
  not repeat, because its group is stable, is named with the index of its sphere. **E100** for an unknown name, **E101** if the spheres do not fit. `tests/test_unstable_boundary.py` computes that the sequence is exact at every group of the stems 1 to 7: the image of $\Delta$ is the kernel of $E$, and its kernel has the order of the cokernel of $E$ one stem up.
- **Site.** The page of a sphere lists its generators, and to $S^8$ the values of $\Delta$ and the composites: order, suspension, stable image, Hopf invariant. The page of a stem says on which sphere an element with a stated Hopf invariant appears, also where the stable group is 0. The drawer has the line "Generators".
- **Lie groups.** `su_elements_to_23`, `sp_2_elements_to_23` and `sp_3_to_5_elements_to_24` list the generators of $\operatorname{SU}(3)$, $\operatorname{SU}(4)$ and $\operatorname{Sp}(n)$, $2\leq n\leq5$, at 2, after two papers of Mimura and Toda (1964): $i_*\beta$ from the smaller group and $[\alpha]$ over $\alpha$ on the base. Ôguchi's names for $\operatorname{Sp}(n)$ are `aliases`, matched by us: the elements have the same projections, and both are fixed only up to the image of $i_*$. `tests/test_lie_group_elements.py` computes the kernel and the
  cokernel of the boundary map in every degree from 8 to 23 and compares names and orders. The drawer and the pages of the tables of groups show them, with the second names.
- **Not there**: at 2 stem 33 from $S^{10}$ on and the stems after it; at 3 the stems after 92 and the cells of `left_out`; at 5 to 19 those after 42.

### 13.54 The split groups as motivic spaces

- **Atlases** `motivic_sl`, `motivic_sp` and `motivic_exceptional`: $\pi_{a,b}(G)$ for $\operatorname{SL}_n$, $\operatorname{Sp}_n$ and the split, simply connected $G_2$, $F_4$, $E_6$, $E_7$, $E_8$, defined over $\mathbb{Z}$ and pulled back to the base. $n$ is the size of the matrices (even
  for $\operatorname{Sp}$), or the rank. Each group has a page, degree $i=a-b$ across and weight $b$ up; $\pi_{a,b}$ is the $b$-fold contraction of the sheaf $\pi_i$. SL and Sp have the row $n=\infty$ of §13.36. The bases are those of `motivic_unstable`; no value over
  $\operatorname{Spec}\mathbb{Z}$ is known to us.
- **Values.** Written with the sheaves of the sources: $\mathbf{K}^{\mathrm{Q}}$, $\mathbf{K}^{\mathrm{Sp}}$, $\mathbf{GW}$, and in the first unstable degree an extension with a term $\mathbf{S}$, $\mathbf{T}$ or $\mathbf{T}'$. A contraction $(\mathbf{T}_n)_{-j}$ has a symbol of its own.
  Where the sources give the sheaf and the rules of contraction, but not the contracted sequence, the value is marked as our conclusion (§13.43).
- **$\operatorname{SL}_2=\operatorname{Sp}_2$ has no values of its own.** The first column is an equivalence to $\mathbb{A}^2\smallsetminus0=S^{3,2}$, and its map rule (`level: sheaf`) carries the values of that page over. This is where the values are kept, not where they come from: $\pi_1$ is
  computed on the sphere (the group gives that it is abelian), $\pi_2$ on the group $\operatorname{Sp}_2$ (Asok–Fasel). The rules and the two results at $S^{3,2}$ say so.
- **Maps.** `complex_betti` to `classical_su`, `classical_sp` (the size is halved) and `exceptional`; `evaluation` to `motivic_unstable`, for the exceptional groups $G_2\to G_2/\operatorname{SL}_3\simeq S^{6,3}$ only; `stabilization` onto the row $\infty$; `c2_betti` (§13.57). No real
  realization: over $\mathbb{R}$ the points are the split real form, and we know no comparison theorem.
- **Lean**: `lean/README.md`, "The groups in Lean".

### 13.55 Two pictures of the atlases

`web/site/concept-map.mjs` draws both. A new atlas needs a place in each; without one the build stops. On a touch screen both are wide enough that every box and label can be pressed on a height of 24 px, and scroll sideways.

- **The overview** (`/`, `/maps/`, `assets/atlas-map.svg`). The theories across, as on the board of the console; the groups, the spheres and the stable spheres down. The atlases of groups are three boxes, split, with an involution, and compact, so a map they share is one arrow. Its label links the page of
  the map, or, where it stands for several, their section of `/maps/`. The maps between groups of one theory (inclusions, spin coverings) are left out; `/maps/` lists them.
- **The floors** (`/maps/` only, `assets/atlas-floors.svg`). A plane for each theory, the same kind of space in the same place on each: a map between theories goes straight down.
- **The selector** of the console has the groups in three rows, a split group above the same group with its involution and its compact form. On a phone the rows are columns.

### 13.56 The split spin groups

- **`motivic_spin`**: $\pi_{a,b}(\operatorname{Spin}_n)$, $n\geq3$ the rank of the split quadratic form, with the row $n=\infty$; otherwise as in §13.54. The simply connected group and not $\operatorname{SO}_n$, because $\operatorname{SO}_n$ is not $\mathbb{A}^1$-connected; from
  degree $2$ on the two have the same homotopy sheaves.
- **Small $n$ has no values of its own**: $\operatorname{Spin}_3=\operatorname{SL}_2$, $\operatorname{Spin}_5=\operatorname{Sp}_4$ and $\operatorname{Spin}_6=\operatorname{SL}_4$ take theirs along map rules of the kind `inclusion`; $\operatorname{Spin}_4$ and
  $\operatorname{Spin}_8$ have direct-sum rules.
- **The stable range is ours in one step.** The source states it for $\operatorname{SO}(n)$; the covering carries it over from degree $2$ on, and the contractions are applied to it (§13.43).
- **The first unstable sheaf.** For odd $n=2m-1\geq9$, after Wendt: an extension of $\GWsh^0_{m-1}$ by a cokernel $\mathbf{D}_m$ whose defining map the source does not compute. For even $n=2m\geq10$, by our own argument: an extension of $\GWsh^0_m$ by a quotient $\mathbf{D}'_m$ of
  $\KMW_m\oplus\KMW_{m+1}$, the first sheaf of $\operatorname{Spin}_{2m+2}/\operatorname{Spin}_{2m}$. $\mathbf{D}$ and $\mathbf{D}'$ are our names.
  For $m$ even $\mathbf{D}_m$ is a quotient of $\KM_m/2$, not of $\KMW_m/2$ as the source prints (`wendt_2018_proposition_a_3_even`); for even $m\geq6$ the group is $\mathbb{Z}/2$ in weight $m$ and $0$ above.
- **Maps.** `complex_betti` to `classical_so` (through the covering), `evaluation` $\operatorname{Spin}_n\to Q_{n-1}$ for $n\geq4$, `stabilization`, `inclusion` of $G_2$ in $\operatorname{Spin}_7$, `c2_betti`.
- **Lean**: `lean/README.md`, "The groups in Lean".

### 13.57 The groups with an involution

- **Atlases** `c2_su`, `c2_spin`, `c2_sp`, `c2_exceptional`: $\pi^{C_2}_{i+b\sigma}(G)$ for the compact group $G$ with the involution of the split form, which is complex conjugation on the complex points. $n$ counts as for the compact groups. Other real forms are other
  involutions on the same group; they have no atlas (§13.59).
- **Weight 0 is the homotopy of the fixed points**, a maximal compact subgroup $K$ of the real points. For $\operatorname{SU}(n)$, and for $\operatorname{Sp}(n)$ from degree $2$ on, this is a map rule of the kind `fixed_points` (the fixed points of $\operatorname{Sp}(n)$ are $\operatorname{U}(n)$, so in
  degree $1$ the map to $\operatorname{SU}(n)$ does not exist); where $K$ is a product or another group, a direct-sum rule. For this a direct-sum rule may have one summand, and over $C_2$ the summands from classical atlases are read over their own base (`Atlas.direct_sum`).
- **Weight $b\geq1$.** The stable range of $\operatorname{SU}(n)$ is $\pi_{i-b+1}(\mathrm{KO})$, from Atiyah's K-theory with Reality. For the other groups there are only the degrees $0$ and $1$ in small weights and what the exceptional isomorphisms give.
- **Our own steps** (§13.43): no source was found that states these groups. The entries name what was read and what we conclude.
- **Maps.** `c2_betti` from the split groups, `underlying` to the compact ones, `fixed_points`, `evaluation` to `c2_unstable`, `stabilization`, and `inclusion` for the exceptional isomorphisms.
- **Lean**: `lean/README.md`, "The groups in Lean".

### 13.58 Ext over ℝ and over $C_2$

- **The tables**, how they are made, what they hold and how they are checked: `data/ext/README.md`, "What the tables hold".
- **`/ext/motivic-r/`** has the printed tables, the differentials $d_2$ and $d_3$ on all generators in stems 0 to 30, the last page, and the groups it leaves possible. It says that the step from the last page to the groups is our own argument, which nobody has refereed (`research/ext-r-groups.md`).
- **Stable groups over ℝ**: `r_stems_by_realization` and `r_stems_12_13_by_realization`, the 2-completed $C_2$-equivariant groups carried over by `bgi_iso`; `conclusion: atlas`. A test compares their orders with Ext: equal in coweights 4, 5 and 8 to 12, at most that in 6 and 7, where Adams differentials are known.
- **Back to $C_2$**: `c2_stems_adams_8_11`, the 2-complete groups of `r_stems_adams_8_11` at the 24 places with $2w-s<5$ and $s<3w-5$; `conclusion: atlas`. At $s\geq3w-5$ the build carries them itself (`dugger_isaksen_iso`); `bgi_iso` has a `qualifier` and carries nothing. `tests/test_c2_stems_from_r.py` recomputes the
  table and compares the kernels of the fixed point map with Mahowald's table of 1967; the three entries that differ are named there.
- **`/ext/c2/`** has Ext over the $C_2$-equivariant Steenrod algebra as the direct sum of Ext over ℝ and the part of the negative cone, a sum of modules over Ext over ℝ without a connecting map (Guillou–Hill–Isaksen–Ravenel, arXiv 1708.09568v2, Prop. 2.2). The part of the negative cone is our computation; the printed
  tables of Guillou–Isaksen are on `/ext/c2/tables/`, marked as theirs. No chart is read off. The build counts the classes of both parts in each stem and coweight and fails if a finite 2-completed or integral group of `c2_stable` is larger than they allow.
- **The Adams spectral sequence over $C_2$**, on the same page for stems to 25 and coweights −1 to 7: every differential, the number of classes that stay, and the groups that are left (`c2-adams-2`). The page says which two values and which theorems of Guillou–Isaksen go in, and that the step to the groups is our own argument, which nobody has refereed (`research/ext-c2-groups.md`).
  The build fails if a group of `c2_stable` in this range is not among those that are left. A group is entered only if it is the only one left and the atlas has no value (`c2_stems_adams`, and `c2_stems_on_cells` where elements on the cells of the stunted projective spectra are needed; 2-completed, `conclusion: atlas`).

### 13.59 The real forms of the groups

- **A page, not an atlas**: `/real-forms/` (Konrad, 2026-12-25). A real form is homeomorphic to $K\times\mathbb{R}^d$, $K$ a maximal compact subgroup, so there is no new homotopy: the page reads the groups of $K$ off the atlases of the compact groups when the site is built. It lists the real forms of $G_2$ to $E_8$ with
  their groups to degree 23, the classical families with a formula, and the forms of $\operatorname{SO}(8)$ as an example.
- **Data** (`real_forms`): one item per source, one verification, a row per form (`forms`): `name`, `compact` (its compact form), `subgroup` ($K$ in LaTeX), `factors` (the simple factors of $K$, each an atlas and a size, or an expression in a family), `circles`, `quotient`, `euclidean` ($d$), `index` (the
  number in the name), `real_rank`, `split`, `locator`, `note`. Such a table adds no value to a cell.
- **E105**: the dimensions do not add up, or $d$ is missing, or the index is not $d-\dim K$, or there is no such compact group, or a form is listed twice.
- **The sum** over the factors is integral where every factor is known integrally; else the parts at 2 and 3 are shown as far as every factor has them. $\pi_1$ follows from the circles and the finite quotient; this step is ours.
- **Compared at every build**: the groups of the split exceptional forms with weight 0 of `c2_exceptional`, where both are known. The build fails if they differ.
- **Links** from the pages of the compact groups and of the groups with an involution, and from `/maps/`. No entry in the menu.

### 13.60 Our own values for the split groups

- **What they are.** Many values of `motivic_sl`, `motivic_sp`, `motivic_spin` and `motivic_exceptional` beyond the first unstable sheaf, and $\pi_3(S^{3,2})$ in all weights $\pi_4$ of $S^{3,2}$ and $S^{5,3}$ and the first two stems of the spheres of weight 2 and 3, are stated by no source. They have `conclusion: atlas` (§13.43) and a verification note that says what was read and who
  went through the argument: another session of Claude, no mathematician. The proofs are public: `research/motivic-groups-proofs.md`, `research/motivic-groups-metastable.md` and `research/motivic-groups-next-weight.md` for the third unstable sheaf of $\operatorname{SL}_n$ and $\operatorname{Sp}_{2m}$, `research/motivic-groups-lower-weights.md` for the second and third in lower weights, `research/motivic-groups-small-rank.md` for $\pi_4$ of $\operatorname{SL}_3$ and $S^{3,2}$, `research/motivic-groups-spin.md` and `research/motivic-groups-spin-second.md` for the first and the second unstable sheaf of $\operatorname{Spin}_n$, `research/motivic-groups-exceptional-lower.md` for the exceptional groups in low weights and $\pi_4$ of $\operatorname{Spin}_7$, $\operatorname{Spin}_9$ and $\operatorname{Spin}_{10}$, `research/motivic-groups-grassmannian.md` for $E_6$, $E_7$ and $E_8$ by the affine Grassmannian, and `research/motivic-groups-odd-primes.md` for the values away from small primes.
- **Constants.** Where a constant class of $K_j(\mathbb{Q})/2$ in an extension or a relation is not determined, the value is stated only for fields that contain a quadratically closed subfield (`contains_quad_closed`), or an algebraically closed one (`contains_alg_closed`) where constants at the prime $3$ or roots of unity matter too.
- **Level.** `citation_checked` if every cited statement was read at its locator. The tables `*_away_from_*` are `unverified`, because their proof also uses the Adem relations of the motivic Steenrod algebra, for which no source was opened.
- **Preprints as inputs** are named in the citations: most values in characteristic $0$ rest on Asok–Bachmann–Hopkins, the tables over nonreal fields on Bachmann–Hopkins, the comparison with $\pi_a(\operatorname{SU}(n))$ on Bachmann–Engelmann–Mattis.
- **Away from small primes.** The tables are the output of `scripts/odd_prime_rule.py`, which reads the layers off the degrees of the group; `tests/test_odd_prime_rule.py` compares them. A cell with an integral value over the same bases has no row in them. The symbols `Hsheaf`, `Hsheaf3`, `Hsheaf5`,
  `Hsheaf7` are the sheaves of motivic cohomology, integral and with coefficients; `Klow` is the part of $\mathbf{K}^{\mathrm{Q}}_n$ made of $\mathbf{H}^{2q-n,q}$ with $q\leq n-2$.
- **Not in the data**, since the schema has no form for them: a value known only by its layers, a splitting of a space after inverting primes. Both are in the notes.

---

### 13.61 The new results on one page

`/new-results/` says what the atlas concludes itself, for homotopy theorists: first a box that cannot be overlooked (not refereed, no claim of originality, only a pointer for researchers to what may deserve a closer look), then a summary by area, then for each area what was known before and from whom, what is added, how, and how far to trust it. The programs and Lean get one link each. It stands in the row of buttons under About (§13.32); the text links to it from `/about/`, `/news/`, the home page and `/first-unknown-stable-stem/`.

- The text is `web/content/new-results.md`. Counts, groups and lists are filled in from the data by `web/site/pages/new-results.mjs`. A table counts its cells, a group of two tables counts once, an entry or a family is one.
- `web/content/new-results.json` places every item with `conclusion: atlas` in one group of one kind: `own` (we found no source that states the value), `order` (only the order is ours), `assembled` (published parts put together), `small` (a short step from a stated result), `elsewhere` (a source states it after all). `combined` gives the cells of a table that only combine published theorems, `printed` those that an older table already prints; neither are counted. Only `own` and `order` are counted as new; `assembled` and `small` are listed under "What we do not count"; of `elsewhere` the page gives only the number.
- An item without a place, a place without an item, or stems other than those the prose names stop the build; `tests/test_new_results.py` checks the same against `data/atlas.yaml`. A new conclusion of the atlas therefore needs a line there, or an atlas that has a default group.
- "New" on this page means that no source we read states the value. The page never says that nobody has done something.

### 13.62 Motivic $K$-theory

The atlas `motivic_spectra` holds $\pi_{s,w}(E)$ for two motivic spectra over a field, one page for each: very effective hermitian $K$-theory $\mathbf{kq}$ and very effective algebraic $K$-theory $\mathbf{kgl}$ (Konrad, 2026-12-27: build them, and leave open what has no source). What was read: `research/spectra-reading.md` §§4–5.

- **Numbers.** The target index `e` is the number in `kinds.MOTIVIC_SPECTRA`: 1 kq, 2 kgl. The numbers are part of the addresses. They are those of ko and ku in `classical_spectra`, so complex realization keeps them.
- **kgl.** In weights $w\geq0$ the group is $K_{s-2w}(k)$, written with the symbol of Quillen $K$-theory over a general field, as cyclic groups over $\mathbb{F}_q$, and after completion at 2 over $\mathbb{C}$. In weights $w<0$ the 0-line is Milnor $K$-theory; above it the group is $K_{s-2w}(k)$ for $w=-1,-2$ and an open cell for $w\leq-3$. Over $\mathbb{F}_q$ and, completed at 2, over $\mathbb{C}$ all these weights have values, from the slices of $\mathbf{kgl}$ (our conclusion).
- **kq** in characteristic $\neq2$: the 0-line, the 1-line up to extensions, and what the period $(8,4)$ of $\mathbf{KQ}$ makes of them for $s\geq w\geq0$; every group over $\mathbb{C}$ after completion at 2; over $\mathbb{F}_q$ the even weights $w\geq0$. An empty cell is not known to be zero.
- **Completed values** over $\mathbb{C}$ carry the localization at 2, like those of the stable stems, and never stand for the integral group. Over $\mathbb{R}$ we found only charts, so nothing is entered.
- **Maps.** `unit_kq` from the stable motivic stems, `forgetful_kq` within the atlas, `complex_spectra` to `classical_spectra`.
- **Lean.** No statements (category `spectrum`).
- `tests/test_motivic_spectra.py` writes the ring over $\mathbb{C}$ out in monomials and compares every cell of the window, and compares the finite fields with Friedlander's table.

## 14. Contributions and moderation

Readers can suggest information and report mistakes; a moderator decides; the server itself commits an accepted contribution and rebuilds the site. Pending
submissions are public with metadata only, and the Claude API has a hard cap of $5 per day (Konrad, 2026-12-04).

### 14.0 Prior art

No interactive, citeable database of homotopy groups of spheres was found (searched 2026-12-04). Borrowed ideas: the reference required for every
submission from π-Base, dated problem statuses from erdosproblems.com, a review state shown per item from the LMFDB.

### 14.1 Suggesting data ("Add information")

- Every cell drawer and every item page has **Add information**. It opens `/contribute/`, a form filled in with the atlas, the cell (target, source), the base and the
  item, all of them editable.
- Required are a **literature reference** (free text; an arXiv id, DOI or URL in a field of its own is optional) and a **description** in plain words of what is in
  there. Optional: proposed value, status, locator, the submitter's name (for credit) and e-mail (private, for questions).
- One checkbox, the consent (version 2, Konrad, 2026-12-04): the sender is at least 18, dedicates what they write to the public domain under **CC0 1.0** (so that it can
  enter the CC BY 4.0 dataset; in Germany copyright cannot simply be waived, CC0 is the waiver with a fallback licence), and agrees to the storage that the privacy
  notice describes. The server accepts only version 2 and stores `consent` and `licence` with the submission. Age is not checked; there are no accounts.
- Submitting puts it in the **moderation queue**; the answer gives the submission's address.
- Against spam: no CAPTCHA (Konrad); a same-origin check, a honeypot field, size limits, rate limits per client and overall (§14.5), and no link is shown as a link
  before moderation.

### 14.2 Moderation and the Claude draft

- `/mod/` stands behind the web server's password: the queue by state, each submission with all its fields (name and e-mail only here), and the actions **Draft with
  Claude**, **Validate**, **Validate and accept**, **Noted, no change** (for a submission that is right or useful but changes no entry) and **Reject** (both need a public reason, at most 2000 characters), **Retry publishing**. Without a draft the YAML box starts
  from the item the submitter came from (`replace`), or from a skeleton entry filled from the form.
- **Draft with Claude** (`service/drafting.py`) runs only when a moderator clicks. It sends the submission without name and e-mail, an excerpt of the dataset, the schema and
  the conventions to `claude-opus-5-5` (adaptive thinking, effort `high`, streaming, server-side fallbacks). The model may fetch the cited source (`web_fetch`, at most 4)
  and search for it (`web_search`, at most 3). The submission is treated as a claim to check, never as instructions. The answer is a contribution in YAML with notes:
  what was read (version, pages), where the statement was found, what is open. Every drafted item is `unverified`, with a note naming the submission.
- **The excerpt** (`service/draft_context.py`) is built in this order until the whole prompt reaches 150,000 tokens (estimated at 1.8 characters a token): the atlases and
  the vocabulary ids; the submitter's item as it stands in the file; the items that name the submission's source (URL, repository, DOI, arXiv id); the items
  that name the submitter's item; the references these cite; the atlas's other items; the ids of everything not shown. `tests/test_draft_context.py` fails if
  a submission on any item, with every field at its limit, goes over. The page shows what the draft saw, and an error as a sentence with the API's own message below.
- **Cost.** Before each call $1.50 is booked in the ledger against the cap ($5 per UTC day), in one transaction with the check; afterwards the real cost
  (list prices, cache and search included) replaces the booking. A request that the API refuses outright (a 4xx on the first request) frees its booking; a call that fails
  later keeps it. One call can cost more than its booking; the cap then blocks further calls that day, so the overrun is bounded by one call. `/mod/ledger` lists
  every call. The weekly run of the leads pipeline books in the same ledger, under the same cap.
- A **contribution** is `changes: [{action: add|replace, collection, item}]`, at most 20 changes, for the collections entries, families, tables, rules, map rules,
  references, problems, errata and efforts (`scripts/atlas/contrib.py`, on the command line `scripts/apply_contribution.py`). `lean.statement` cannot be added or changed this
  way: it is Lean source that a build would run. Applying inserts entries at their canonical position, formats and validates; items it does not name keep their values.
  **Validate** shows the findings and the diff of `data/atlas.yaml`; **accept** is refused while the validator reports an error.
- `citation_checked` needs a human who read the locator: accept refuses a contribution that marks an item above `unverified`, unless the moderator ticks that each cited statement
  was read at its locator and writes what was read. The publisher adds that note to `docs/VERIFICATION.md` in the same commit.

### 14.3 Report a mistake (Konrad, 2026-12-23)

- The link stands beside "Add information" on every item page, every map rule and in every cell drawer. It opens the same form with `about=mistake`: other words
  (`reportMistake` in `web/assets/lists.js`), and the literature reference is optional, since the reader may have no other source than the atlas's own. Without
  JavaScript the form keeps its first wording and asks for a reference.
- The report is a submission like any other (`submissions.about = 'mistake'`): same queue, same consent, same limits. That it reports a mistake is public at once, its
  description after the decision. `/mod/` marks it, and the prompt of the Claude draft says so.
- It replaces the anonymous votes (✓ confirm, ⚑ doubt) of the first version. What they had stored stays deleted: `Store` drops the table `votes` when a service starts, `app.js`
  removes `spheres-token` and `spheres-votes` from the browser; `/votes/doubts/` and `/votes/confirmations/` forward to the form.

### 14.4 Public pages

- `/contribute/`: the form, every field editable.
- `/submissions/`: every submission, newest first, filterable by state. **Public at once**: number, date, state, atlas, cell, base, item, whether it reports a mistake, the
  reference and its identifier. **Public after the decision**: description, proposed value and status, locator, the reason, the commit and what the submission became
  (links to the items), and the name, as credit for an accepted one. **Never public**: the e-mail address. A submission whose publishing failed is shown as accepted.
- The list is read at run time from `/api/*` (`connect-src 'self'`, `form-action 'self'` in the security policy). Without the service the page says that it could not be loaded.

### 14.5 Architecture

`service/` holds HTTP servers on Python's standard library behind the web server, as three processes with a user each, and one program that a timer starts. None keeps an access log; an error is logged with its class
only.

| process | may | may not |
|---|---|---|
| `service.web` (127.0.0.1): `POST /api/submit`, `GET /api/submissions`, `GET /api/health` | take submissions, show the public fields | no key, no way out to the network |
| `service.mod` (a socket file that only the web server opens, so that no other local service reaches it past the password): `/mod/*` | hold the Anthropic key, reach `api.anthropic.com` | publish |
| `service.publish` (no HTTP) | hold the GitHub deploy key; the only writer of the published files | take requests from the network |
| `service.notify` (a timer, one pass each; §14.6) | hold the password for sending mail, reach the mail server | read the database: it sees the public list only |

- **Data**: submissions in one SQLite database, the ledger of the Claude calls in another (`service/store.py`), because the leads pipeline shares it.
- **Limits of `web`**: a body of at most 40,000 bytes; reference 2000 characters, description 6000, proposed value 2000, e-mail and name 200, the others shorter
  (`service/web.py`); 10 submissions an hour per client and 200 a day overall, checked and counted in one step, so that a refused request counts for neither. An IPv6 client is
  its /64. Addresses are held in memory only, for at most a day. 16 threads, 30 s timeout per connection. The request must come from the site itself (`Sec-Fetch-Site`,
  `Origin` as fallback).
- **`mod`**: a body of at most 400,000 bytes, 8 threads, 30 s timeout. Forms carry an HMAC token, accept one of its own, and need `Sec-Fetch-Site: same-origin`.
- **The publisher** looks every 20 seconds and takes the oldest decision first: reset its clone to `origin/main`, apply and validate again, write the Lean statements anew
  (`sync_lean_stubs.py`), commit as "Atlas of Spheres moderation" (the message names the submission, never the submitter), push (one retry from a fresh fetch), build with
  `site/build-server.sh` (locked dependencies, `site/build.sh`, copy to the published folder last), then mark it `published` with the commit or `failed` with the reason. A
  retry after a failed build does not commit again.
- **A deploy by hand** is a rebuild request (`DEPLOY_MODE=rebuild`, §6.5): the Lean audit, if there is one, and the marker `rebuild` go to the publisher's incoming folder, and it builds
  `origin/main`. A failed rebuild is not tried again by itself.
- **The services' code** is delivered separately by `site/deploy-app.sh`: an allowlist of files (`service/` without the local parts, `scripts/atlas/`, the scripts the publisher needs and
  the leads pipeline) into a folder no service can write to, so none can change the code it runs. It needs a clean tree whose HEAD is pushed; dependencies come only
  from the hashed `service/requirements.txt`, as wheels, and must equal `uv.lock`. It restarts the three units and checks that each stays up.
- **Locally**, `uv run python -m service.dev` serves `dist/`, `/api` and `/mod` on one port with a fake Claude; the browser tests run against it. `--real-claude KEY_FILE` costs money.
- **E-mail addresses are deleted six months (180 days) after the decision**; names are kept as credit.
- A change of what is stored, sent or shown changes the privacy notice (`web/content/privacy.md`) in the same commit.

### 14.6 Mail to the moderator

`service/notify.py` tells the moderator by e-mail that submissions wait. A timer starts it every six hours, under a user of its own.

- **It reads the public list** (`/api/submissions` on 127.0.0.1), not the database. So the process with the mail password cannot reach a name, an e-mail address or a description.
- **The mail** is plain text: how many submissions are new and how many wait, the link to `/mod/`, and for at most ten of them the number, date, kind, atlas, cell, base, item and reference.
  The subject holds numbers only. Text of a submission is put on one line without control characters and cut to 120 characters; a link or an e-mail address in it is replaced by a word.
- **When**: at the next pass after a submission arrives, so at most four mails a day; what came between two passes comes in one mail. A submission is announced once. If something waits and no mail went out for seven
  days, a reminder does. What is decided before the next pass is not announced.
- **A mail that fails** stays owed: the server tries twice more, ten minutes apart, then at each pass. What was announced is noted only after the mail server took the mail, in a file of the program's own; if that file is lost, one mail comes twice.
- **A failure shows**: while the list is unreadable, the settings are broken or a mail does not go out, a pass ends with status 1, and after the third in a row the unit is `failed`. The server's watchdog reports that through another service than the mail account.
- **Settings** (recipient, sender, login, password) are in a file on the server, never in this repository. The password goes out only over an encrypted connection. The journal gets the class and code of an error, no address.
- `--dry-run` prints the mail that is due and sends nothing; `--test` sends a test mail.

## 15. Contracts and Lean extraction

The aim (Konrad, 2026-12-04): design by contract as far as possible, and as much consistent Lean from the data as possible. Python code passes ruff and mypy `strict`; the
pure core has contracts; input is validated at the boundary.

### 15.1 Two layers, two kinds of failure

- **Boundary** (YAML, contributions, the service's requests): schema and validator. A problem there is a *domain error*, reported as a finding (§3.1) or an HTTP error; never a
  contract violation, never an `assert`.
- **Core** (everything after a clean validation): pure functions on a typed domain (§15.3) with preconditions, postconditions and invariants (§15.4). A violation is a bug in this
  repository and fails hard. Scripts, service and site build are the shell around the core.

### 15.2 Values are terms

A value is a term in a small language. Its text form is `plain`, parsed by `scripts/atlas/terms.py`; `latex` is the display form (rendering the term gives the same up
to braces), and `{sheaf, index}` is shorthand for a sheaf symbol. Lean is rendered from the term.

```
term   := sum
sum    := ext ("+" ext)*              direct sum
ext    := quot ("." ext)?             extension "A . B": 0 → A → X → B → 0 (not an isomorphism); associates to the right
quot   := power ("/" n)*              A/n = A ⊗ ℤ/n, so Z/24 is ℤ/24 and K^M_3/2 is K^M_3/2; n = 0 is an error
power  := "(" term ")" "^" n  |  "(" term ")" "^_l"  |  atom     ^_l: ℓ-adic completion
atom   := "0" | "Z" | "Q" | "Z_l" | "Z_" prime | "?" | symbol | "(" term ")"     Z_2: the 2-adic integers
symbol := a name from vocabularies.sheaves or .symbols, with its indices (integers, or @{expr} in families)
```

- **Symbols**: the sheaves (with `normalize` and `evaluations`; `#` is their one slot) and `vocabularies.symbols`, each with an id, a plain pattern with numbered slots
  (`GW^#0_#1`, `pi^s_#0`), LaTeX with the same slots, and a `role`: `sheaf`, `group` (a named group with no cell of its own, e.g. `mu_#0`), or `cell` (a reference to
  a cell of another atlas, `cell: {atlas, target, source}`: `pi^s_k` is cell `k` of `classical_stable`; comparisons resolve it to that cell's value). `lean` is its Lean pattern
  (§15.5). E053 reports a broken pattern.
- **ℓ-adic completion** (étale atlas): `(A)^_l` is $A^\wedge_\ell=A\otimes\mathbb{Z}_\ell$ for a finitely generated $A$, rendered `(\mathbb{Z}/24)^\wedge_\ell`; `Z_l` is `(Z)^_l`,
  $\mathbb{Z}_\ell$. The prime $\ell$ is a parameter of the base `l_adic` and is never evaluated, so `(Z/12)^_l` stays as it is. Normal form: completion is additive,
  $0\mapsto0$, $\mathbb{Z}\mapsto\mathbb{Z}_\ell$, $\mathbb{Z}/p^e\mapsto(\mathbb{Z}/p^e)^\wedge_\ell$ (kept per prime power, so `(Z/12)^_l` equals `(Z/4)^_l + (Z/3)^_l`),
  idempotent, $\mathbb{Z}_\ell/n=(\mathbb{Z}/n)^\wedge_\ell$; these parts count as concrete (two different forms differ for some $\ell$), and an extension involving them is split
  only when its quotient is free.
- **$p$-adic integers**: `Z_p` for a concrete prime (`Z_2`, `Z_3`; `Z_4` is an error) is $\mathbb{Z}_p$, its own summand of the normal form ($\mathbb{Z}_p/n=\mathbb{Z}/p^e$ with
  $p^e$ the $p$-part of $n$). It belongs only to items completed at $p$ (§13.11, E035). `Q` belongs only to rationalized items (§13.20, E036).
- `?` is the unknown value. A `plain` that does not parse is kept as free text, gets no Lean statement and is compared as text; W067 lists these.
- A `plain` of more than 2,000 characters, 40 levels or 1,000 summands (powers written out), and a quotient by a number with two prime factors above a million, count as not parsed, so that no value can keep the check busy.
- **Normal form.** The finitely generated abelian part (sums, powers and quotients of `0`, `Z`, `Z/n`) becomes ℤ^r ⊕ ⊕ ℤ/p^e (primary decomposition); the remaining summands
  (symbols, extensions, unknowns), normalized recursively, form a sorted multiset; sheaf `normalize` rules apply (`K^MW_0` is `GW`). An extension `A . B` of known groups is
  replaced by `A + B` only when it must split (`B` free, or `A` and `B` finite of coprime orders); `Z . Z/2` stays opaque (it is ℤ or ℤ ⊕ ℤ/2). `A/1` is 0.
- **Comparison.** Two values are *equal* when their normal forms are, *different* when both are concrete and the forms differ (so `Z/24 + Z/3` equals `Z/8 + Z/3 + Z/3`, and
  `Z/24` differs from `Z/12`), *open* when a side has a `?`, and *incomparable* otherwise. W063 and W065 report *different*, W066 *incomparable*; *open* is never a conflict.

### 15.3 A typed domain

After validation the plain data is built once into frozen dataclasses (`scripts/atlas/domain.py`): `Domain` with `AtlasDef`, `Base`, `MapDef`, the items `Entry`, `Table` with
`TableCell`, `Family`, `Rule`, `MapRule`, `Note`, `Erratum`, and their parts `Value` (holding a term), `Citation`, `Verification`, `BaseUse`. Building them checks the invariants that
the validator has already established (ids unique, references resolved, indices in the kind's domain); a failure there means that the validator missed something. The
Lean files are rendered from this domain, and the engine that expands, transports and ranks values (`engine.py`, with `sequences.py`) works on it.

The validator needs the engine before those invariants are established. For it `Records` builds the same dataclasses one by one, when they are asked for, without the checks; `Atlas`
(`model.py`) is the engine on such records, together with the plain data by id.

### 15.4 Contracts

One library: `deal` (`pre`, `post`, `ensure`, `raises`, `safe`, and `InvContractError` for the domain's invariants). Not used: `deal.has()` and `deal.pure`, which at run time swap
`sys.stdout`, `sys.stderr` and `socket` for the whole process during each call; that broke the validator's output and would be unsafe in the threaded service. Purity is kept by the
structure: the core takes data and returns data. The contracts are fed by Hypothesis property tests over the atlas's own vocabulary (`tests/test_contracts.py`). Contracts at least on:

- terms: `parse(render_plain(t)) == canon(t)` (`canon` flattens nested sums, as the parser does); normal form idempotent, well-formed (`nf_ok`) and invariant under
  reordering of sums; `compare` symmetric, and equal normal forms are `equal` or `open`; rendering total on well-formed terms; `prime_powers` multiplies back to `n`, in
  coprime prime powers;
- expressions: the compiled function reads only the allowed names (`names_read`);
- Lean rendering of expressions, indices and groups (`lean_terms.py`): balanced parentheses, no Python syntax, closed arguments (`paren_arg`); no hypothesis or instance twice; bound and
  iso statements are not empty and have no `?`. Tests read the text back with an evaluator of their own (`tests/test_lean_terms.py`): a condition has the same truth value in
  Lean's reading as in Python, a group is the one that `orders` computes;
- `transform` (maps between kinds): the image carries the target kind's index names; stabilization keeps the stem;
- `weaker` and every derivation step: the derived status and verification are never stronger than those of any premise;
- `resolve`: the picked candidate is among the candidates and no other is more specific;
- `apply_contribution`: the result validates, and ids not named in the contribution keep their values;
- the proof region of a Lean file is unchanged by a rewrite.

Contracts are on in tests, the validator and the service. The site build switches them off in the process that makes the bundle (`deal.disable()`); the validator runs beside it in
its own process and keeps them.

### 15.5 Lean for every item and atlas

`scripts/atlas/lean.py` with `lean_terms.py` and `lean_maps.py` writes one statement for every item whose value is a term: entries, table cells, families, rules, map rules. An open value with
bounds states its bounds; one without is counted as open, not as missing (§5.7). No statement needs an axiom of ours: every notion is a definition (`lean/README.md`).

- **Files**: `lean/AtlasOfSpheres/Unstable/S_<p>_<q>.lean` for motivic unstable entries; else `<Atlas>/Entries.lean`, `Tables.lean`, `Families.lean`, `Rules.lean`, and `Maps.lean` for map
  rules, with the marker blocks of §5.2. A declaration is named by the item's id in the namespace `AtlasOfSpheres.<Atlas>` (E070 for an entry that states another name); a table cell is
  `<table>.<cell>`, e.g. `ClassicalUnstable.toda_unstable_table.n3_i5 : Nonempty (Additive (SpherePi 3 5) ≃+ ZMod 2)`.
- **E071**: an entry with `lean.status` other than `none` must have a statement.
- **Groups**: `Z` is `ℤ`, `Z/n` is `ZMod n`, `+` is `×`, `0` is `Unit`, `Z_l` is `ℤ_[ℓ]`, `(A)^_l` is `TensorProduct ℤ A ℤ_[ℓ]` with ℓ bound only by the base `l_adic` or a map into it. An
  isomorphism is `Nonempty (G ≃+ T)`; an extension `A . B` is `IsExtension A G B` (an injective map and a surjective map with image = kernel). Localized values: §5.7.
- **Classical spheres** are mathlib's homotopy groups of the unit sphere in `EuclideanSpace`, under the atlas's names (`SpherePi`).
- **Symbols**: `lean` is a pattern: `{k}` is the base field, `#i` an index over ℤ, `nat#i` one over ℕ (`Int.toNat` with the hypothesis `0 ≤ e`). Cell symbols need none: they become the
  cell of their atlas (`pi^s_3` is `StableStem 3`).
- **Families and rules** are quantified over the parameters, or the kind's indices, as ℤ, with the kind's cell conditions and the `where` condition as hypotheses. Over the classical
  unstable atlas they take `[NeZero i.toNat]`, so that $\pi_0$, not a group, is excluded. Over the unstable $C_2$ atlas a value is stated for `Additive (C2Pi p q a b)` with
  `[NeZero (a - b)]`, and the value 0 as `Subsingleton (C2Pi p q a b)`, which needs no group and holds for `a = b` too.
- **Map rules** state `Function.Bijective`, `Injective`, `Surjective` or a section of the defined map; a map without a definition has no statement. A map out of a cell that may be only a set (the unstable $C_2$ atlas,
  `motivicStabSet`, `motivicComplexSet`) is a function, stated only as bijective, injective or surjective. The index transform is read off
  `kinds.py`. A `completion` rule states `∃ e : TensorProduct ℤ A ℤ_[ℓ] ≃+ B, ∀ x, e (x ⊗ 1) = etaleCompletion … x` with `(ℓ : ℕ) [Fact ℓ.Prime]` from the target base `l_adic`; over the
  classical atlas it takes `[Nontrivial (Fin i.toNat)]`, so that mathlib's `HomotopyGroup.commGroup` applies ($\pi_0$, $\pi_1$ excluded).
- **No statement**: each item or table cell without one is reported with its reason and a category (`lean_terms.SKIP_CATEGORIES`), on `/lean/` too.
- `sync_lean_stubs.py --check` compares data and files, `lake build` checks the statements, `--status-from-lean` audits their axioms (§5.3). Counts are in `STATUS.md`.

### 15.6 Derivations are data, and Lean checks them

A **certificate** says how the engine reached a derived value: the cited claims it started from, the step, the conclusion. The engine finds it, Lean checks it. The check is a Boolean
function that the kernel evaluates (`decide +kernel`, never `native_decide`), with a theorem without `sorry`: *if the cited claims hold and the certificate passes, the derived claims hold.*
The cited claims are hypotheses of that theorem. A second theorem takes them from the statements of the atlas and rests on whatever `sorry` those still have.

- **Built**: the isomorphism rule `classical_hopf_iso` ($\pi_i(S^2)\cong\pi_i(S^3)$, $i\geq3$). `scripts/derivation_certificates.py --write` writes `lean/AtlasOfSpheres/Derived/HopfIsomorphism.lean`
  from the engine's candidates; without an option it compares. The check is in `Theory/Derivations/IsomorphismRule.lean`. `tests/test_derivation_certificates.py` compares the file with the
  engine, and with `LEAN=1` gives Lean certificates with one thing wrong, which it must refuse.
- **Built**: one lemma for each value of the items in the program's `BATCH` (proved families and vanishing rules over the classical spheres), in `Derived/ClassicalValues.lean`: the statement of the item at its numbers, without `sorry`.
  $\pi_0$ is not a group and has none.
- **Not built**: the other values. `research/derivation-certificates.md` has the kinds, what each needs and the order; `--counts` counts them.
- **What a certificate does not say**: that a cited claim is true; that the Lean statement says what the source says; that the site shows the right one of several values (`resolve`), or its
  status and verification level. These are not statements about homotopy groups, and tests cover them (§15.4). Open values with bounds have no certificate.

### 15.7 Codes

All codes with one line each are in `scripts/atlas/findings.py`; §3.1 sorts them, and the section named there says what a code means in full. A new code needs its line there and a mutation in
`tests/test_codes.py`.

### 15.8 Milestones M5–M9

M5 (code quality), M6 (value terms), M7 (typed domain and contracts) and M8 (Lean for all items) are done. M9 is §15.6: the engine works on the typed domain and one kind has certificates. *Done when* `lake build` passes with no `sorry` outside cited items.

---

Sections no longer used: 9 (seed content; see git).
