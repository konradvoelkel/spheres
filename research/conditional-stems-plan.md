# Plans for further conditional Lean work on the stable stems

> 2026-12-26. Proposed; nothing here is decided. What exists is in `conditional-stems.md`: the stems 109 at 3 and 110 at 3, at 2 and as a whole group. Konrad asked for extensive plans.
> *Conditional* means: a theorem with named hypotheses that are not proved in Lean. No such theorem proves a stem.

## 1. The answer in short

- **The next step is one general theorem, not another stem.** The rows of Lin–Wang–Xu (LWX) for one stem now go into Lean literally, and the counting is general. A theorem "rows give the group" with a generator would cover **71 stems up to
  126** at once (§2, measured). Seventy of them have a known group, so it would also be the test on known stems that we lack.
- **It gives no new stem.** Beyond 90 the stem 110 is the only one with complete rows. Everything else there has an open differential, extension or target.
- **For new stems the gap is naturality.** Today "this row means that in homotopy" is a hypothesis. With maps of spectral sequences and their convergence, which mathlib and TauCeti have, it becomes a theorem. That is the package with the
  greatest gain in trust (package C).
- **Not worth it now:** proofs of single differentials, Toda brackets as real objects, the stems 85 and 86.
- **Recommended order:** A (reader for complete stems), B (cards for the review), C (naturality), D (109 at 2 as its test), then stop and look. E to H only if a stem is to be published that needs them.

## 2. What was measured

A script read all rows of LWX for the stems 1 to 126 (`S0_AdamsE2_ss.csv`, `C2_AdamsE2_ss.csv`, `cofseq_S0__C2__S0.csv`, Zenodo 14875701). *Complete* means: no open differential in or into the stem, a named row for each class under
$S\to S/2$ or under multiplication by 2, and no target that an open differential of $S/2$ could still hit.

| | Stems |
|---|---|
| complete | 71: the stems 1 to 62 without 23, then 64, 65, 74, 75, 76, 81, 84, 88, 89 and **110** |
| of these, with a known group in the atlas | 70 (all but 110) |
| of these, order and number of cyclic summands agree | **70 of 70** |
| of the 71, the group follows from these two numbers alone | 48 (38 elementary, 10 with one $\mathbb Z/4$) |
| the other 23 need the chains of multiplications by 2 too | 13 with two steps more than summands, 6 with three, 4 with four or five |

*Limits.* The script ran once and is not in the repository. We did not check how far LWX's tables were fitted to the literature, so the agreement is not a fully independent confirmation; it does test our reading of the rows. The value for 84 in the atlas is itself our conclusion.

**What is missing beyond 90** (from the same run; S: an open differential of the sphere, i: a row to $S/2$ or by 2 without a named target, C: a target in $S/2$ that may be hit):

| Missing | Stems from 91 to 126 |
|---|---|
| only i | 97 |
| only S | 116 |
| i and C | 93 |
| S and i | 92 |
| S and C | 91, 94, 101, 103, 104, 108, 109, 123 |
| all three | the other 23 |

So a conditional theorem on one of these always has, beside its rows, a hypothesis that is an argument of ours or a printed one. The atlas's stems 91, 92, 93, 97, 109 are of this kind.

## 3. The packages

*Size* counts Lean against the example: 110 at 2 took about 1,700 lines (group theory 290, rows 150, theorem 260, whole group 120, models 850), written and compiled in this session in well under an hour. Where I have no such basis I say so. The
review by a person is not included anywhere.

### A. The reader: from complete rows to the group

- **Goal.** One theorem: for lists `rows`, `image rows` and `double rows` that are complete for a stem, the 2-primary group. One generated file with the 71 lists.
- **Steps.** (1) The rank from the image rows (exists for 110: `CofibreRows.card_multiples_le`; make it general). (2) The chains: $2^k\pi$ from below by the double rows. (3) Which groups remain: a decidable function on partitions; the theorem
  says "one of these", and "this one" if the list has length one. (4) The generator, with a test against the files. (5) Consistency for all lists at once (exists: `exists_hasRows`; add the group side).
- **Uses.** `Rows.lean`, `ImagesAndLayers.lean`, `RowsModel.lean`. **Size.** About that of 110 at 2 again; the generated file is long and trivial for the kernel.
- **Hypotheses.** Per stem: the rows, convergence, exactness, `not_hit`. No argument of ours.
- **What it gives.** A test of the reading on 70 known stems, by the kernel. It would show if our reading of a column were wrong. For the atlas: nothing new, but the list of what each stem below 63 rests on in LWX.
- **Stop** if step 3 leaves more than about ten of the 71 stems with several groups; then keep the 48.

### B. Cards for the review of the hypotheses

- **Goal.** Reviewing a conditional theorem should not need Lean.
- **Steps.** (1) A script that lists, for a theorem, every hypothesis with its docstring, kind (row, print, standard, ours) and locator. (2) For rows, the raw lines beside the Lean list. (3) A second reader (a fresh agent, without our notes)
  reads each source at its locator and answers: does it say this? (4) The answers in a log like `docs/VERIFICATION.md`.
- **Size.** Small. **What it gives.** The only check on the weak side of the whole method. I would do it before any theorem is shown to anyone.
- **First use.** The ten inputs of 109 and 110 at 3, and the seven of 110 at 2.

### C. Naturality: reading a row becomes a theorem

- **Goal.** A map of spectra gives a map of spectral sequences and a filtered map of the groups. From this: if $a$ detects $y$, and $f_*(a)$ is not hit, then $f(y)\ne0$ and is detected by $f_*(a)$.
- **Now a hypothesis:** the field `row` of `Reading`, the fields of `CofibrePosition`, and the detection in tmf. **Afterwards** only $f_*$ on $E_2$, the differentials of the target, and "the map is compatible".
- **Steps.** (1) `ConvergesTo` as a case of TauCeti's `SpectralSequence.Convergence`, so that `Convergence/Hom.lean` applies. (2) Detection of an element by a class on the page 2. (3) The lemma above for jump 0. (4) Jump $r\ge1$: only the
  weak form, that $i(y)$ lies in a higher filtration; a jump row stays a hypothesis about homotopy. (5) 110 at 2 and the test of stem 86 again on this basis.
- **Size.** Unknown: it depends on how well TauCeti's filtered objects meet our subgroups. Step 1 decides it. **Stop** if step 1 needs more than a few hundred lines; then prove the lemma for `ConvergesTo` alone.
- **What it gives.** The stem 86 mistake could no longer enter by a misreading of a jump-0 row, because the row would have only one form.

### D. 109 at 2, and with it the whole stem 109

- **Goal.** $(\mathbb Z/2)^4\oplus\mathbb Z/4$, then the statement of the atlas entry `classical_stable_pi_109` (at 3 it is done).
- **The argument.** The rows leave one differential open, $d_5(D_{11})$. It is not zero because its image in the cofibre of τ is not (Isaksen–Wang–Xu's algebraic Novikov row `DD11`; Gheorghe–Wang–Xu for the identification; the motivic and
  the classical sequence joined by realization).
- **With C** the step is a theorem from three rows and two maps; **without C** it is one hypothesis "$d_5(D_{11})\ne0$", and the theorem says little. One target in $S/2$ is also open there (marked C in §2) and needs an argument.
- **Size.** After C small. **What it gives.** A first conditional theorem with two spectral sequences, and a stem that is in the atlas.

### E. The 3-primary stems 111 to 158

- **Goal.** The ledger of the push gives a 3-primary group in every stem from 111 to 158 (129 included since its recheck). A generated conditional theorem for each.
- **Steps.** (1) `PageInputs` general: a table of orders and a list of differentials, as `HasRows` at 2. (2) The propagation: a differential times a permanent cycle; needs a multiplicative structure, or the products as rows. (3) Extensions:
  `Lift` hypotheses by kind (from $S/3$, from $\alpha_1$, from $\beta_1$). (4) Known stems first: Ravenel's table to 108, of which 99 of 106 stems agree with the ledger and the others are open in it.
- **Size.** Step 1 small, because `Rows.lean` works at any prime after one change; step 2 not estimated. **What it gives.** The cleanest case of "bookkeeping": few inputs, long consequences. No whole stem of the atlas grows, since the
  2-primary parts there are unknown.
- **A known trap for the test.** The stems 75 ($\mathbb Z/9$ across two filtrations) and 81.

### F. Products: the stems 94 and 93

- **Goal.** $\pi_*$ as a graded ring in the hypotheses, so that arguments such as $\eta^2u=2v$ are steps and not inputs.
- **94** ($\mathbb Z/4\oplus(\mathbb Z/2)^5$, ours, no second reader yet): $D\ne0$, $D=\eta^2u$, $2u=0$, and $\eta^2u=\langle2,\eta,2\rangle u=2\langle\eta,2,u\rangle$. In Lean the last equality is one hypothesis; the rest is a page.
- **93**: `conditional-stems.md` §7. Wang–Xu, Cor. 1.10, has been read since; so the point about $\theta_5$ is closed in the note of the push.
- **State of Lean.** We found no product on `StableStem`. For conditional theorems a ring with hypotheses is enough; that it is *the* product would be one more hypothesis.
- **Size.** Small in Lean for each stem. **Worth it** only after a second reader has checked the argument for 94; Lean does not replace this reader.

### G. Extensions by the geometric boundary theorem

- **Goal.** `Lift110`, `Lifts109` and the lifts of E from a permanent cycle on $S/3$ or $S/(3,v_1^k)$, with the theorem itself (Ravenel, Theorem 2.3.4) as one general hypothesis instead of a new one for each stem.
- **Steps.** (1) State it for a short exact sequence of pages and a long exact sequence of groups. (2) Test the statement on $\alpha_1$ and $\beta_1$. (3) Derive X110 and X109. (4) Then its proof, for filtered complexes only.
- **Risk.** A general hypothesis that is slightly wrong is worse than ten special ones, because it makes all uses empty. So step 2 and a model come first. **Size.** Not estimated.

### H. Fewer hypotheses, one kind at a time

| Hypothesis | Could it be proved? | What it needs |
|---|---|---|
| exactness for $S/2$ | in reach, I think | the long exact sequence of a cofibre for the stable stems of the atlas; not looked into |
| $\pi_{110}$ finite | known theorem | Serre's theorem in Lean; does not exist as far as we know |
| nothing at $p\ge5$ | no | the same machinery as at 3 |
| $E_2$ from Ext | not at this range | Ext is proved for $t\le30$; the stem 110 needs $t$ up to 164. The compiled checker is thought plausible to 100 (`verified-programs.md`) |
| convergence | no, for now | the Adams spectral sequence in Lean; part of the roadmaps of Tau Ceti |
| the differentials of LWX | not one by one | their proof tables have about 6 million lines; a replay in Lean needs C, products and brackets first |

The last row is the one large idea here: a **checker for LWX's proofs**, whose rules (Leibniz, naturality, exactness) are hypotheses and whose steps the kernel or a proved program replays. It would turn "machine-proved by others" into "checked by
us from named rules". First question, an hour of reading at most: how many proof rows does the stem 110 depend on? The number decides.

### I. Showing it (needs Konrad)

As proposed in `conditional-stems.md` §6: one line below the argument, a link to the cards of B, never the label or the count of "proved in Lean". With A it would apply to 71 stems, so the wording should be decided before A is shown anywhere.

### Not planned

- **85**: its mechanism has no positive test; a referee is needed.
- **86**: the $d_4$ at (87,11) of $S/2$ is open in LWX's own table. A theorem "if $d_4=0$ then this group, else that group" would be correct and easy, and says what `stems-push.md` §5 says already.
- **Toda brackets as objects**: need spectra or a triangulated category for the stable stems; TauCeti's work comes first.

## 4. Order and dependencies

| Step | Needs | May run beside |
|---|---|---|
| A reader | – | B, C |
| B cards | – | A, C |
| C naturality | – | A, B |
| D 109 at 2 | C | E |
| E 3-primary | the change in `Rows.lean` from A | D |
| F 94, 93 | a second reader for 94 | everything |
| G boundary theorem | C, the lists of E | F |
| H, checker for LWX | C, G; the count of rows first | – |

After D there is a natural end: two whole stems, all complete stems, a review of the inputs, and reading rules that are theorems. I would then decide again.

## 5. Rules for all packages

The five rules of `conditional-stems.md` §8, and three from the work on 110 at 2:

6. The list in Lean is compared by a test with the published file, and where possible with a table of our own (for 110: the number of rows in each filtration is that of our Ext table).
7. "Not hit in the target" is a field of its own, with its own source.
8. If two routes lead to the same number, take the one whose rows are all named. For 110 the route by lifts to $S/2$ has one row without a named source, (110,15).

## 6. For Konrad to decide

1. Whether to go on at all, and if so with A, B and C in this order or only A and B.
2. The wording for the site (I), before anything is shown.
3. Whether the inputs should also be read by a person outside; for the seven inputs of 110 at 2 this is perhaps the most useful single question to an expert.
