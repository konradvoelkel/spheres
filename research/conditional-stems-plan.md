# Plans for further conditional Lean work on the stable stems

> 2026-12-26. A to E are built (Konrad, 2026-12-26), E without its step 2; F and much beyond it since 2026-12-27; G and H are proposed, and nothing of them is decided; I is done. What exists is in `conditional-stems.md`: every stem up to 98, and 101, 102, 105, 106, 108, 109 and 110, a few of them only up to two or three groups. Konrad asked for extensive plans.
> *Conditional* means: a theorem with named hypotheses that are not proved in Lean. No such theorem proves a stem.

## 1. The answer in short

- **The first step was one general theorem, not another stem** (A, built). The rows of Lin–Wang–Xu (LWX) for one stem now go into Lean literally, and the counting is general. A theorem "rows give the group" with a generator would cover **71 stems up to
  126** at once (§2, measured). Seventy of them have a known group, so it would also be the test on known stems that we lack.
- **It gives no new stem.** Beyond 90 the stem 110 is the only one with complete rows. Everything else there has an open differential, extension or target.
- **For new stems the gap was naturality** (C, built). "This row means that in homotopy" was a hypothesis. With maps of spectral sequences and their convergence, which mathlib and TauCeti have, it becomes a theorem. That is the package with the
  greatest gain in trust (package C).
- **Not worth it now:** proofs of single differentials, Toda brackets as real objects.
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

### A. The reader: from complete rows to the group (built 2026-12-26)

`conditional-stems.md` §11: one theorem, 70 generated stems besides 110, the known group in 65 of them. The five stems 45, 47, 51, 74 and 81 have theorems of their own since (§20 and §21 there); 74 and 81 still leave two groups.

### B. Cards for the review of the hypotheses (built 2026-12-26)

[`conditional-inputs.md`](conditional-inputs.md), with one reading by a fresh agent. **Open:** a reading by a person; the rows of the 70 stems were read by a script only.

### C. Naturality: reading a row becomes a theorem (built 2026-12-26)

*Result:* `conditional-stems.md` §12. All five steps, with step 1 well below the limit; step 4 as planned, so a jump row is a hypothesis about homotopy. Of the stem 86 only the rule is done, not the stem. The plan was:

- **Goal.** A map of spectra gives a map of spectral sequences and a filtered map of the groups. From this: if $a$ detects $y$, and $f_*(a)$ is not hit, then $f(y)\ne0$ and is detected by $f_*(a)$.
- **Now a hypothesis:** the field `row` of `Reading`, the fields of `CofibrePosition`, and the detection in tmf. **Afterwards** only $f_*$ on $E_2$, the differentials of the target, and "the map is compatible".
- **Steps.** (1) `ConvergesTo` as a case of TauCeti's `SpectralSequence.Convergence`, so that `Convergence/Hom.lean` applies. (2) Detection of an element by a class on the page 2. (3) The lemma above for jump 0. (4) Jump $r\ge1$: only the
  weak form, that $i(y)$ lies in a higher filtration; a jump row stays a hypothesis about homotopy. (5) 110 at 2 and the test of stem 86 again on this basis.
- **Size.** Unknown: it depends on how well TauCeti's filtered objects meet our subgroups. Step 1 decides it. **Stop** if step 1 needs more than a few hundred lines; then prove the lemma for `ConvergesTo` alone.
- **What it gives.** The stem 86 mistake could no longer enter by a misreading of a jump-0 row, because the row would have only one form.

### D. 109 at 2, and with it the whole stem 109 (built 2026-12-26)

*Result:* `conditional-stems.md` §13. The $d_5$ is a theorem from facts over $\mathbb C$ and in the cofibre of τ. The open target in $S/2$ is avoided: the proof uses the map from $S/2$ to the top cell. The plan was:

- **Goal.** $(\mathbb Z/2)^4\oplus\mathbb Z/4$, then the statement of the atlas entry `classical_stable_pi_109` (at 3 it is done).
- **The argument.** The rows leave one differential open, $d_5(D_{11})$. It is not zero because its image in the cofibre of τ is not (Isaksen–Wang–Xu's algebraic Novikov row `DD11`; Gheorghe–Wang–Xu for the identification; the motivic and
  the classical sequence joined by realization).
- **With C** the step is a theorem from three rows and two maps; **without C** it is one hypothesis "$d_5(D_{11})\ne0$", and the theorem says little. One target in $S/2$ is also open there (marked C in §2) and needs an argument.
- **Size.** After C small. **What it gives.** A first conditional theorem with two spectral sequences, and a stem that is in the atlas.

### D′. 108 at 2 and at 3, and with it the whole stem 108 (built 2026-12-26)

*Result:* `conditional-stems.md` §16. Not planned here before; it uses the table and the $d_5$ of D, and a lemma on classes $h_0a$ that is now a theorem from steps of the Adams tower.

### E. The 3-primary stems 111 to 158 (built 2026-12-26, without step 2)

**Built** (`conditional-stems.md` §15): one theorem and one table for the stems 109 to 158, instead of one theorem for each. Steps 1 and 3 are done. Step 2 is not: the differentials that follow from others are inputs with a reason, not theorems.
Step 4 is not done in Lean; the blind test of the ledger to the stem 108 was done outside. What was planned:

- **Goal.** The ledger of the push gives a 3-primary group in every stem from 111 to 158 (129 included since its recheck). A generated conditional theorem for each.
- **Steps.** (1) `PageInputs` general: a table of orders and a list of differentials, as `HasRows` at 2. (2) The propagation: a differential times a permanent cycle; needs a multiplicative structure, or the products as rows. (3) Extensions:
  `Lift` hypotheses by kind (from $S/3$, from $\alpha_1$, from $\beta_1$). (4) Known stems first: Ravenel's table to 108, of which 99 of 106 stems agree with the ledger and the others are open in it.
- **Size.** Step 1 small, because `Rows.lean` works at any prime after one change; step 2 not estimated. **What it gives.** The cleanest case of "bookkeeping": few inputs, long consequences. No whole stem of the atlas grows, since the
  2-primary parts there are unknown.
- **A known trap for the test.** The stems 75 ($\mathbb Z/9$ across two filtrations) and 81.

### F. Products: the stems 94 and 93 (built 2026-12-27)

*Result:* `conditional-stems.md` §18, with maps of homotopy groups in place of a ring, and no brackets. The same tools gave 86, 96, 102, 105 and 106 (§17, §18). The plan was:

- **Goal.** $\pi_*$ as a graded ring in the hypotheses, so that arguments such as $\eta^2u=2v$ are steps and not inputs.
- **94** ($\mathbb Z/4\oplus(\mathbb Z/2)^5$, ours, no second reader yet): $D\ne0$, $D=\eta^2u$, $2u=0$, and $\eta^2u=\langle2,\eta,2\rangle u=2\langle\eta,2,u\rangle$. In Lean the last equality is one hypothesis; the rest is a page.
- **93**: `conditional-stems.md` §7. Wang–Xu, Cor. 1.10, has been read since; so the point about $\theta_5$ is closed in the note of the push.
- **State of Lean.** We found no product on `StableStem`. For conditional theorems a ring with hypotheses is enough; that it is *the* product would be one more hypothesis.
- **Size.** Small in Lean for each stem. **Worth it** only after a second reader has checked the argument for 94; Lean does not replace this reader.

### G. Extensions by the geometric boundary theorem (built 2026-12-29, without step 4)

*Result:* `conditional-stems.md` §27. One rule for every map whose image $p$ kills, products included; the geometric boundary theorem is its hypothesis and is not proved. The plan was:

- **Goal.** `Lift110`, `Lifts109` and the lifts of E from a permanent cycle on $S/3$ or $S/(3,v_1^k)$, with the theorem itself (Ravenel, Theorem 2.3.4) as one general hypothesis instead of a new one for each stem.
- **Steps.** (1) State it for a short exact sequence of pages and a long exact sequence of groups. (2) Test the statement on $\alpha_1$ and $\beta_1$. (3) Derive X110 and X109. (4) Then its proof, for filtered complexes only.
- **Risk.** A general hypothesis that is slightly wrong is worse than ten special ones, because it makes all uses empty. So step 2 and a model come first. **Size.** Not estimated.

### H. Fewer hypotheses, one kind at a time

| Hypothesis | Could it be proved? | What it needs |
|---|---|---|
| exactness for $S/2$ | in reach, I think | the long exact sequence of a cofibre for the stable stems of the atlas; not looked into |
| $\pi_{110}$ finite | done 2026-12-28: not needed | it is enough that the stems are torsion, which is proved (`StableStemTorsion.lean`) |
| nothing at $p\ge5$ | no | the same machinery as at 3 |
| $E_2$ from Ext | not at this range | Ext is proved for $t\le30$; the stem 110 needs $t$ up to 164. The compiled checker is thought plausible to 100 (`verified-programs.md`) |
| convergence | no, for now | the Adams spectral sequence in Lean; part of the roadmaps of Tau Ceti |
| the differentials of LWX | not one by one | their proof tables have about 6 million lines; a replay in Lean needs C, products and brackets first |

The last row is the one large idea here: a **checker for LWX's proofs**, whose rules (Leibniz, naturality, exactness) are hypotheses and whose steps the kernel or a proved program replays. It would turn "machine-proved by others" into "checked by
us from named rules". First question, an hour of reading at most: how many proof rows does the stem 110 depend on? The number decides.

### I. Showing it (done 2026-12-27)

Konrad, 2026-12-27: the site should mention these proofs. They have a section on `/lean/` (`#conditional`) and a sentence on `/new-results/`; no entry carries a mark. The proposal was:

As proposed in `conditional-stems.md` §6: one line below the argument, a link to the cards of B, never the label or the count of "proved in Lean". With A it would apply to 71 stems, so the wording should be decided before A is shown anywhere.

### Not planned

- **85**: built since as a conditional theorem (§21 there). Its mechanism still has no positive test, so the input needs a referee.
- **86**: built since (§18 there), without the open $d_4$ of $S/2$; one element of order 2 in filtration 7 decides.
- **Toda brackets as objects**: need spectra or a triangulated category for the stable stems; TauCeti's work comes first.

## 4. Order and dependencies

| Step | Needs | May run beside |
|---|---|---|
| C naturality (built) | – | everything |
| D 109 at 2 (built) | C | E |
| D′ 108, whole (built) | D | F |
| E 3-primary (built, without the products) | – | D |
| F 94, 93, and 86, 96, 102, 105, 106 (built) | – | everything |
| G boundary theorem | C, the lists of E | F |
| H, checker for LWX | C, G; the count of rows first | – |

What is left at 2 is what the inputs do not decide: 74, 78, 81 and 98 (two groups), 106 (three), 95 (four), 104 (five), and the stems with open differentials, 99, 100, 103, 107 and from 111 on (123 has a list of three, 124 one of five). More Lean does not help there; a new argument in homotopy would. For the orders of those stems there are bounds (`conditional-stems.md` §25).

## 5. Rules for all packages

The five rules of `conditional-stems.md` §8, and three from the work on 110 at 2:

6. The list in Lean is compared by a test with the published file, and where possible with a table of our own (for 110: the number of rows in each filtration is that of our Ext table).
7. "Not hit in the target" is a field of its own, with its own source.
8. If two routes lead to the same number, take the one whose rows are all named. For 110 the route by lifts to $S/2$ has one row without a named source, (110,15).

## 6. For Konrad to decide

1. Whether to go on later with G or H, with the products of E, or with the unstable groups (`conditional-stems.md` §26).
2. Whether the inputs should also be read by a person outside; for the seven inputs of 110 at 2 this is perhaps the most useful single question to an expert.
