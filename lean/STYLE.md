# The style of the Lean files

Read this before you write a file. When a proof counts as done, and other rules of work, are in `research/lean-plan.md`
§4. Each rule here has an example from our own files that keeps it and one that breaks it (lines as of 2026-12-18). The
aim is one sentence of Konrad's: a human can follow a plain-text argument that is generated from beautiful Lean code. The
argument is generated from the docstrings and the statements (§8), so most rules below are rules about what a reader of
that page sees.

The rules hold for new code at once. Old code is brought up to them file by file; what each file owes is
listed by `scripts/lean_debt.py` (§8).

## 1. Generality: a lemma is stated where its proof lives

Before a proof is written, write down the statement and ask: does the proof use the particular number, group, field or
homotopy theory? If not, state it without. Is there a second instance in the atlas, or is the general statement the one
of the textbook? Then prove the general one and make the atlas statement a corollary of one or two lines. Otherwise the
special statement stays: no generality on speculation.

Every module docstring has a paragraph **Generality**: which hypotheses are used where, which instances the atlas uses,
what the next instance would be.

- Keeps it: `Theory/Classical/FirstStem.lean:34`. "`map_reverseLoop` holds for the loops of any space … The conjugation
  argument (`map_flipSphere`) is special to $n = 2$: it uses the Hopf map."
- Breaks it: `Theory/Classical/Freudenthal.lean` has no such paragraph, although `isNConnected_succ` (line 75) is about
  any map to a simply connected space and everything after it about spheres. The reader has to find that out from the
  `variable` lines.

## 2. Names and layout are mathlib's

[Naming](https://leanprover-community.github.io/contribute/naming.html) and
[style](https://leanprover-community.github.io/contribute/style.html) of mathlib, in short: a theorem is named by what
it states, the conclusion first, in `snake_case` (`Function.Bijective f` gives `bijective_f`); a definition is
`lowerCamelCase`, a type or structure `UpperCamelCase`; lines have at most 100 characters; `:= by` ends the line of the
statement; hypotheses that do not fit are indented by four spaces, the proof by two.

- Keeps it: `Freudenthal.bijective_sphereSuspensionHom` (`Freudenthal.lean:277`),
  `FirstStem.nonempty_addEquiv_zmod_two` (`FirstStem.lean:375`).
- Breaks it: `FirstStem.spherePi_three_four` (`FirstStem.lean:403`) is named by its object; its statement is
  `Nonempty (Additive (SpherePi 3 4) ≃+ ZMod 2)`, and TauCeti calls the like statement
  `nonempty_addEquiv_int_homotopyGroup_three_sphere2`. `AtlasOfSpheres.e0` (`Theory/Equivariant/EquivariantSignRow.lean:25`)
  is a name of two letters in the namespace of the whole library. Line 307 of the same file has 121 characters.

A name that proofs of the atlas statements use is not renamed in passing: a rename keeps the old name as a deprecated
alias (`@[deprecated (since := "…")] alias old := new`).

**`theorem` and `lemma`.** A `theorem` is a step of the argument: a sentence a written proof would contain. A `lemma` is
a fact about the encoding that a reader of the mathematics takes for granted: the value of a map in coordinates, a base
point that is preserved, a compatibility of two constructions, a rewriting rule for `simp`. The generated page shows
theorems in full and folds lemmas and instances to one line, so the choice of the keyword decides what the reader sees.

- Keeps it: `lemma rotVec_one` (`FirstStem.lean:196`, "for $t = 1$ the rotation is the complex conjugation") beside
  `theorem map_flipSphere` (`FirstStem.lean:282`, "the reflection of $S^2$ acts trivially on $\pi_3(S^2)$").
- Breaks it: `theorem sphereMove_apply` (`TauCeti.lean:173`, "`sphereMove x y` sends $x$ to $y$") stands in the outline of
  the first stem as a step of the proof that $\pi_4(S^3) \neq 0$.

## 3. The docstring is the text of the proof

Every declaration has a docstring; every file has a module docstring with its title, what the file proves and by which
route, the main definitions, the main results, the paragraph Generality (§1) and the references (§7).

- **A theorem**: the first paragraph is its statement as a sentence of mathematics, the part to remember in bold. If the
  proof puts several steps together, a second paragraph `Proof: …` says how, and names each step by its Lean name in
  backticks. The page turns those names into links, and lists below the paragraph what the proof really uses, so a
  paragraph that names a step the proof does not use shows.
- **A lemma**: the sentence that would stand at that step of a written proof. One line.
- **A definition**: what the object is, in the words of the mathematics, and what Lean's printer loses: the ambient
  space of a sphere, the base point, the indexing (`n = m + 2`), the sign or the order of a convention.
- Docstrings are written in Verso, Lean's own markup, as in mathlib (since 2026-12-26; `doc.verso` in `lakefile.toml`).
  Mathematics is LaTeX in a code span after a dollar (``$`\pi_4(S^3) \cong \mathbb{Z}/2` ``; displayed: two dollars),
  bold is `*x*`, italics `_x_`; a literal `*`, `_`, `[`, `]`, `{` or `}` outside code and formulas gets a backslash; a
  heading is at most one level below the one before it; a table stands between two lines of three backticks. The build
  fails on a mistake in the markup, but not on Markdown that Verso reads as something else (`$x$`, `**x**`):
  `tests/test_lean_docstrings.py` finds that.
- A Lean name or term stands in backticks without a role, as in mathlib. A file offered to TauCeti needs the roles of
  its guide (`docs/verso-docstrings.md` there). A theorem of mathlib or TauCeti that carries a step is named or marked
  "(TauCeti)".
- Not in a docstring: the Lean statement read aloud, the tactics, the history of the file.

Keeps it, `FirstStem.spherePi_three_four` (`FirstStem.lean:403`):

```lean
/-- *$`\pi_4(S^3) \cong \mathbb{Z}/2`.*

Proof: the suspension $`E \colon \pi_3(S^2) \to \pi_4(S^3)` is onto (the edge of Freudenthal's
theorem, `Freudenthal.surjective_sphereSuspensionHom`) and $`\pi_3(S^2) \cong \mathbb{Z}`
(`spherePi_two_three`), so $`\pi_4(S^3)` is a quotient of $`\mathbb{Z}`. It is not zero
(`not_subsingleton_pi_four`), and each of its elements has order two (`mul_self_eq_one_pi_four`).
Such a group is $`\mathbb{Z}/2` (`nonempty_addEquiv_zmod_two`). -/
```

Breaks it: the same theorem at `v0.7.0` said only ``/-- **`π₄(S³) ≅ ℤ/2`.** -/``, and its page read "Proof from 7, 71,
123, 124, 125". `Theory/Equivariant/EquivariantSignRow.lean` has no module docstring, and its first theorem
(`sphereCongr_apply_coord`, line 9) has no docstring; on 2026-12-18, 629 of the 1,712
declarations that the proved statements used had none.

## 4. A proof has at most about 50 lines

A proof is cut into named lemmas where a written proof would begin a new sentence. This is the same rule as §3: each
piece gets its sentence. A proof that cannot be cut is usually a statement that was not found yet.

- Keeps it: `FirstStem.spherePi_three_four` has nine lines of proof on five named steps, and the page shows the five.
- Breaks it: `cubeCompression_signMapsMap_succ` (`Theory/Equivariant/EquivariantCompression.lean:151`) has 89 lines,
  `BottMap.bottS_surjective` in `Theory/Groups/` 85; on the page each is one step with one sentence. Nine proofs on the proof paths are over the limit.

## 5. No `erw`, no `simp` that is not the last tactic, no raised heartbeats

`erw` and a `simp` in the middle of a proof break when mathlib moves; raised heartbeats hide a proof that is too large
(§4). A `simp` in the middle becomes `simp only [...]` (ask `simp?`) or a `suffices` with the simplified goal.

- Keeps it: `lemma finrank_sphere … := by simp` (`Freudenthal.lean:171`): the `simp` closes the goal. No file of the
  library raises `maxHeartbeats` today.
- Breaks it: `erw [c2SignSuspensionLoop_apply]` (`Theory/Equivariant/EquivariantUnderlying.lean:348`; nine `erw` in the
  library); `simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] <;> simp at hv <;> …`
  (`Theory/Groups/ClassicalGroupsValues.lean:77`).

A new file passes mathlib's style linters (the command in §8 runs them on one file).

## 6. A general lemma goes to `ForMathlib/` or `ForTauCeti/`

A lemma that is about no object of the atlas goes to `ForMathlib/` or `ForTauCeti/`, under the path it would have there,
written as it would be there (their header, `Type*`, their module system); a theory goes to its folder under `Theory/`.
Nothing leaves the repository without Konrad; `research/lean-upstream.md` is the list of what is prepared.

- Keeps it: `ForMathlib/Topology/LocalHomeomorphSection.lean` (a section of a local homeomorphism over a closed set
  extends to a neighbourhood).
- Breaks it: `Freudenthal.mono_of_epi_int` (`Freudenthal.lean:220`), about modules isomorphic to $\mathbb{Z}$, in a file
  on spheres; `FirstStem.nonempty_addEquiv_zmod_two` (`FirstStem.lean:375`), about abelian groups; `flipFirst` and
  `det_flipFirst`, a reflection of $\mathbb{R}^{n+1}$ and its determinant, in `Theory/Equivariant/EquivariantSignRow.lean`,
  from where the classical first stem imports them.

## 7. A reference comes with the locator that was read

The module docstring names the source of a statement with the place that was read: the version, and the number of the
theorem or the page. A source that was not read is named as such, without a locator.

- Keeps it: `Theory/KTheory/GrothendieckWittDeloop.lean:69`, "Schlichting, arXiv:1209.0848v3, Theorem 5.5 and
  Proposition 5.6".
- Breaks it: `Theory/Classical/Freudenthal.lean:30` names Freudenthal's paper of 1938 without a place and without
  saying whether it was read. (`FirstStem.lean:42` says of the same paper that it was not read.)

## 8. The page of the argument, and the checks

The page of a proved statement, made from the Lean code alone (`lean/ArgumentExport.lean` follows the proof term through
our declarations and stops at mathlib and TauCeti; `scripts/argument_page.py` writes one HTML file into `build/`):

```bash
uv run python scripts/argument_page.py AtlasOfSpheres.ClassicalUnstable.serre_stem_1
```

A proof is done when the page of its statement was read from top to bottom and can be followed, and no
declaration on it is without a sentence. What the files on the proof paths owe to this page, area by area (the second
command runs mathlib's linters over every file on the paths, a few minutes the first time; it keeps its results by file):

```bash
uv run python scripts/lean_debt.py export
```

```bash
uv run python scripts/lean_debt.py lint
```

```bash
uv run python scripts/lean_debt.py report --out build/lean-debt
```

mathlib's linters on one file (from `lean/`; nothing is written into the build):

```bash
lake env lean -Dweak.linter.mathlibStandardSet=true -Dweak.linter.flexible=true AtlasOfSpheres/Theory/Classical/FirstStem.lean
```
