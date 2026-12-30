# Conditional Lean proofs for stable stems

> 2026-12-26. An exploration with a working example. **Built:** the 3-primary parts of the stems 109 and 110, the 2-primary part of 110 and with them the whole stem 110 follow, checked by Lean's kernel, from
> lists of named hypotheses (`lean/AtlasOfSpheres/Theory/Conditional/`), with proofs that the hypotheses at 2 and at 3 do not contradict each other; since then also the whole stems 109 (§13) and 108 (§16), and theorems on every stem up to 98 and on 101, 102, 104, 105, 106, 123 and 124 (§17 to §22). No `sorry`, no axiom of ours. **Not built, a proposal:** §6 (how to show it), §7 (what next; in detail in `conditional-stems-plan.md`). Nothing of the Lean part is in
> the atlas, and no stem is proved here. The stems 85, 93, 108, 109 and 110 are in the atlas as conclusions of ours, by their arguments. The arguments for the stems are ours and unrefereed; they are in [`stems-push.md`](../proofs/stems-push.md).

## 1. The answer in short

- **What a conditional proof gives.** A complete list of what a stem rests on, and the certainty that the steps from that list to the group have no gap. For 109 and 110 the list is short: 16 orders in a table, four differentials that
  are not zero, two that are zero, convergence, and one input on extensions for each stem.
- **What it does not give.** Any evidence for the list. A misread table or a wrongly quoted theorem goes in as a hypothesis, and Lean accepts it. The review moves from the argument to the hypotheses; it does not go away.
- **A limit that is easy to miss.** The Adams–Novikov spectral sequence is not defined in Lean, so the theorem speaks of *some* spectral sequence with the listed properties. If the group is $(\mathbb Z/3)^2$, such a spectral sequence exists for
  trivial reasons (our model). As a statement in Lean, "there is a spectral sequence with all this" thus says the same as the conclusion. What carries the mathematics is the claim, outside Lean, that *the* Adams–Novikov spectral sequence has the properties.
- **Stem 86.** Not caught by the kernel alone. Caught if the row of the table is written down as what it literally says: then the step to "not divisible by 2" cannot be proved, and Lean has a counterexample. Had the row been written down
  as we misread it, the proof would have been one line and accepted (§5).
- **110 at 2** (§10): seven inputs, the rows entered literally. Writing them down found one place where the table says less than our argument used, the class (110,15). The value does not change.
- **All stems with complete rows** (§11): one general theorem reads 70 more stems, and gives the known group in 65 of them. In the other five the rows alone do not decide, and it says only the order.
- **The reading of rows** (§12): for a row of jump 0 it is now a theorem, from a map of converging spectral sequences. For a row with a jump it stays a hypothesis about homotopy.
- **109 at 2 and the whole stem** (§13): the one differential that the table leaves open is a theorem, from facts over $\mathbb C$ and in the cofibre of τ. The table alone allows the other answer.
- **The 3-primary stems 109 to 158** (§15): one theorem and one table for all 50. Lean shows that the table leaves no differential open and gives the groups; the table contains deductions of ours.
- **The whole stem 108** (§16): two lines that the table leaves open are settled by theorems, one from the table of the stem 109 and one from a lemma of ours on the Adams tower.
- **Every stem from 1 to 98** (§17 to §22) now has a theorem of this kind, and so have 101, 102, 105, 106, 108, 109 and 110. In 74, 78, 81 and 98 the hypotheses leave two groups, in 106 three, and in 95 four.
- **What is left out**: 99, 100, 103, 104, 107 and everything from 111 on at the prime 2. There the table leaves differentials open for which we have no argument.
- **The inputs as cards** ([`conditional-inputs.md`](conditional-inputs.md)): each hypothesis with its source and Lean statement, and what fresh readers found (§11, §14, §15, §16, §23).
- **Recommendation.** Worth it as a form of bookkeeping for a stem we want to publish; not worth a campaign for single stems. If it goes on, then with general theorems: `conditional-stems-plan.md`.

## 2. The shape of a conditional theorem

```lean
theorem threePrimary_stableStem_110 {E : StemSpectralSequence} (h : PageInputs E)
    (C : ConvergesTo E 110 (ThreePrimaryStem 110)) (hx : Lift110 C) :
    Nonempty (ThreePrimaryStem 110 ≃+ (Fin 2 → ZMod 3))
```

- **The conclusion is about the atlas's own group.** `ThreePrimaryStem n` is the 3-primary component of `StableStem n`, the stable stem the statements of the atlas use.
- **The hypotheses are of four kinds**, and each has a name, its source and a plain sentence in its docstring:

| Kind | In the example | Could it be proved later? |
|---|---|---|
| Rows of a table | the orders on $E_2$ | yes in principle: a certificate from `oddnov`, after $BP_*BP$ is defined (`verified-programs.md` §7, steps 4 and 5) |
| Differentials, print and a product | four that are not zero, two that are zero | the products as the table; the printed differentials not soon |
| Convergence | `ConvergesTo` | only after the spectral sequence is defined |
| Extensions | `Lift110`, `Lifts109`, statements about elements of the homotopy group | the exact sequence of $S/3$ perhaps; the detection needs the geometric boundary theorem |

- **The spectral sequence is mathlib's** (`CategoryTheory.SpectralSequence`), of abelian groups, indexed by stem and filtration. We define only what convergence means here (`ConvergesTo`), with subgroups, so that a topologist can read it. TauCeti has a general
  `SpectralSequence.Convergence` with filtered objects; it gives ours (`ConvergingStem.convergesTo`, §12). TauCeti also counts dimensions over a field (`DimensionCount.lean`); we need orders, because extensions are the question.
- **Hypotheses about homotopy elements are the best ones**: "some element killed by 3 has filtration exactly 2" can be checked by a reader without knowing how Lean encodes a page.

## 3. The example

### 3.1 The inputs

Position $(n,s)$ is stem and filtration, $d_r\colon(n,s)\to(n-1,s+r)$. BS is Belmont–Shimomura, arXiv 2109.01059v2; R is Ravenel, 2nd ed. The column "read" says what was opened for this note; the rest is taken from the reports of the push.

| | Input | Kind | Source | Read here | Used for |
|---|---|---|---|---|---|
| T | orders on $E_2$ in the stems 107 to 111 | table | `data/ext/adams-novikov-3.json` for $s\ge2$ (a test compares); line 1 is the image of $J$ | table yes | both |
| D1 | $d_5(\beta_1^5\beta_4)=\alpha_1\beta_1^7\beta_{3/3}\ne0$, $(108,12)\to(107,17)$ | print, linearity, table | BS Table 1; R p. 280 | BS yes | 109 |
| D2 | $d_5(\alpha_1\beta_1x_{96})=\alpha_1\beta_1^3x_{75}\ne0$, $(109,7)\to(108,12)$ | print, linearity, table | BS Lemma 3.4 | yes | 109 |
| D3 | $d_5(\alpha_1\beta_1^5x_{57})=\pm\alpha_1\beta_1^8\beta_2\ne0$, $(110,14)\to(109,19)$ | print, linearity, table | R p. 280 ($d_5(\eta_1)=\pm\beta_1^3\beta_2$) | yes | both |
| D4 | $d_9(\alpha_1\beta_1^5\beta_4)=\beta_1^{11}\ne0$ on $E_9$, $(111,13)\to(110,22)$ | print, linearity | BS, proof of Lemma 2.5 ($d_9(\alpha_1\beta_4)=\beta_1^6$); R p. 280 | BS yes | 110 |
| P1 | $d_5=0$ on $\beta_{9/8}$, $(110,2)$ | print | BS Theorem 5.1 and its proof | yes | both |
| P2 | $d_5=0$ on the image of $J$, $(111,1)$ | print | R Theorem 5.3.7(a) | yes | 110 |
| C | the spectral sequence converges to the 3-primary part | standard | – | – | both |
| X110 | some $x$ with $3x=0$ has filtration exactly 2 | ours, from print | BS Lemma 4.3 (a permanent cycle of $S/3$ over $\beta_{9/8}$); R Theorem 2.3.4; exactness | yes | 110 |
| X109 | $x,y$ with $3x=3y=0$ in filtration 3, independent modulo $F^4$ | ours, from print | $x=\alpha_1\{x_{106}\}$, $3\alpha_1=0$; $y=j(j_2(u))$, BS Lemma 5.6 and the proof of Theorem 5.1; $\alpha_1$ injective on $E_2^{106,2}$ (table) | BS yes | 109 |

In D4 the hypothesis is that $\beta_1^{11}$ is still not zero *on the page 9*. In Lean this is needed as stated; on paper it was a half sentence.

### 3.2 The deduction

*Stem 109.* On $E_5$: $(109,7)\to(108,12)\to(107,17)$ with orders $9,9,3$.

1. D1: the second kernel has order 3. D2: it is the image of the first map. So $E_6^{108,12}=0$, and the first kernel has order 3; with P1 nothing comes in, so $|E_6^{109,7}|=3$.
2. D3: $E_6^{109,19}=0$.
3. T: $(109,3)$ has no source, and its only target $(108,12)$, for $d_9$, is zero by 1. It keeps order 9. After $E_6$ nothing else can happen.
4. The order is $9\cdot3=27$, with $F^4=F^7$ of order 3.
5. X109: the elements killed by 3 contain $F^4$, $x$ and $y$, at least 27 elements. So $3$ kills the group, which is $(\mathbb Z/3)^3$.

*Stem 110.*

1. D3: $E_6^{110,14}=0$ and $E_6^{109,19}=0$. D4: $E_{10}^{110,22}=0$.
2. $(110,2)$: no source; the targets are $(109,7)$, zero by P1, and $(109,19)$, dead. $(110,6)$: the source is $(111,1)$, zero by P2; the target is $(109,19)$, dead. Both keep order 3.
3. The order is 9, with $F^3=F^6$ of order 3. X110 gives an element of order 3 outside, so the group is $(\mathbb Z/3)^2$.

### 3.3 The Lean files

| File | Content |
|---|---|
| `FilteredGroups.lean` | order of a filtered group; $p$ kills it if enough elements of order $p$ exist; the control $\mathbb Z/9$ |
| `PageOrders.lean` | $\lvert E_{r+1}\rvert\cdot\lvert\operatorname{im}d_r\rvert=\lvert\ker d_r\rvert$; positions that stay trivial or stay the same; `ConvergesTo` |
| `ThreePrimary.lean` | the hypotheses and the two theorems; also the orders alone, without X (`card_stem_109`, `card_stem_110`) |
| `ThreePrimaryModel.lean` | a spectral sequence with all the properties; the same pages with $\mathbb Z/9$ |
| `CofibreImage.lean` | stem 86 (§5) |

About 1,300 lines, half of them the model. Lean checks each file in 4 to 8 seconds.

## 4. Keeping a hypothesis from being empty or false

| Check | What was done | What it finds | What it does not find |
|---|---|---|---|
| A name, a source and a sentence for each input | docstrings of `PageInputs`, `Lift110`, `Lifts109` | nothing by itself; it makes the review possible | – |
| Consistency | `exists_model`: one spectral sequence with all the properties, for both stems, with the lifts | contradictory inputs, from which everything would follow | false inputs that fit together |
| A control with the other answer | `exists_model_zmod_nine`: the same pages converge to $\mathbb Z/9$ | that X110 is really needed and not hidden elsewhere | whether X110 is true |
| Table against file | `tests/test_conditional_stems.py` | a typing error in the Lean table | an error of `oddnov` |
| Wrong inputs | 28 variants, below | inputs the proof does not use; that the proof notices a change in the others | a proof that breaks shows only that *this* proof needs the input |

**Wrong inputs** (run once by hand, on copies of the file; not a test in the repository):

| Change | 109 | 110 |
|---|---|---|
| order three times larger at (107,17), (108,12), (109,3) or (109,7) | breaks | holds |
| the same at (109,19) or (110,14) | breaks | breaks |
| the same at (110,2), (110,6) or (110,22) | holds | breaks |
| the same at (107,1), (107,5), (107,13), (108,4), (111,1), (111,9) or (111,13) | holds | holds |
| an extra class at (108,8) / (109,11) / (110,10) / (111,5) | breaks / breaks / holds / holds | holds / breaks / breaks / holds |
| without D1 or D2 | breaks | holds |
| without D3 or P1 | breaks | breaks |
| without D4 | holds | breaks |
| without P2 | holds | breaks |
| X110 without "not in $F^3$" | holds | breaks |
| X109 without independence | breaks | holds |

So seven of the sixteen orders do not matter at all, as long as the positions are there. This table is the clearest answer to "what does the stem rest on".

**A stem whose answer is known.** The 3-primary stem 75 has, outside the image of $J$, the same shape as 110: one class of order 3 in each of two filtrations (5 and 9, table). There the group is $\mathbb Z/9$: $3x_{75}=\alpha_1\beta_1^2\beta_2^2$ (R Table A3.4,
p. 369; atlas note `three_primary_classes_stems_31_80`). So counting alone would give the wrong answer, and our theorem rightly gives none without the input X. **This corrects a sentence of the push:** the report of its first worker says that 109 and
110 are the first stems at 3 with $E_\infty$ in two filtrations. They are not; 75 is an earlier one, and 81 another (filtrations 3 and 7 on $E_2$, order $3^2$ left). It does not touch the argument for 109 and 110, which excludes the extension, but it is a warning:
such extensions do occur. We have no known stem on which the *positive* use of X was tested.

**What none of this catches:** a misquoted theorem, an error in the table that both programs share, a hypothesis that is true of another spectral sequence than the one meant, and a wrong indexing convention used throughout.

## 5. Stem 86: would it have been caught?

*The mistake.* The first check read a row of jump 0 in the file of Lin–Wang–Xu, for the class $a$ in $(86,16)$, as "$i(y)\ne0$ in $\pi_{86}(S/2)$, so $y$ is not twice another element". The row only says $i_*(a)\ne0$ in Ext of $S/2$. The class $i_*(a)$ can be
hit by a differential of $S/2$ although $a$ is not hit in $S$, and then $i(y)$ may be zero there.

*In Lean* (`CofibreImage.lean`, one position of the two spectral sequences):

| How the input is written down | What Lean says |
|---|---|
| "$i_*(a)\ne0$ in Ext" (what the row says) | no proof exists: `exists_two_dvd_of_algebraicImage` has $\pi=\mathbb Z/4$, $y=2$, $i_*(a)\ne0$ |
| "$i_*(a)$ is not hit by a differential of $S/2$" | proved: `not_two_dvd` |
| "$i(y)\ne0$ in homotopy" (what we took it to say) | proved in one line: `not_two_dvd_of_image_ne_zero` |

So the claim "it would have caught the mistake" is half right. The first check held the third line to be what the file says, and in that belief one writes the third line down. Then Lean has nothing to object to. The mistake shows only
if a rule separates two things: a row is entered as its literal content, and the reading of rows is a theorem of its own. That rule could be kept without Lean too; Lean makes it impossible to skip.

*Would a test on known stems have shown it?* Probably not. We looked at all 382 rows of the file with a known 2-extension up to stem 94: no target has a row that says "$i_*\ne0$", of jump 0 or any other. In stems where the file is
complete the wrong reading never gives a wrong answer. It does so only where a row is open, and there we have nothing to compare with.

*The present argument for 86* rests on a row of jump 1 at $(86,14)$. In this form its input is "that class survives in $S/2$", and `proofs/stems-push.md` §5 says which two differentials it needs. A conditional proof would state these and add little.

## 6. Showing it in the atlas (a proposal, nothing changed)

- Never as "proved in Lean", nor in its colour, count or filter. That label stays for proofs of the statement itself without extra hypotheses.
- If such a stem enters the atlas, its status and verification come from the argument, as for any other entry. One line may stand below the argument: "The steps from the inputs to the group are checked in Lean; the inputs are not", with a link to the
  list of inputs, each with its source.
- The list is the useful part for a reader. It could be generated from the docstrings of the hypotheses, as the argument pages are.
- Not a field of the schema before there are at least three such stems. Until then a citation-like note in the entry is enough.

## 7. The next stems, and what they cost

Judged from this example, the Lean part is small once the inputs are written as a numbered list. The larger part is the review of the hypotheses, which nobody has done yet.

| Stem | Deduction | Hypotheses | Worth it? |
|---|---|---|---|
| 110 at 2 | $(\mathbb Z/2)^8\oplus(\mathbb Z/4)^2$: twelve classes, two multiplications by 2, and one element of $\pi_{110}(\mathrm{tmf})$ | the rows (literal!), exactness for $S/2$, the ring map to tmf, $\bar\kappa\{w\}^2\ne0$ there | **done**, §10 |
| 109 at 2 | $(\mathbb Z/2)^4\oplus\mathbb Z/4$: count and one extension | one $d_5$ that is itself derived from the cofibre of τ | **done** with that derivation, §13 |
| 86 | short | the order, and one element of order 2 in filtration 7 | **done**, §18 |
| 85 | long | a Toda bracket in the cofibre of τ, the geometric boundary theorem, and a mechanism without a known case | **done** as a theorem with this as an input, §21; the input needs a referee, not a kernel |
| 93 | below | below | **done**, §18; the bracket is an input there, not proved |

**Stem 93 on paper.** The claim is $\mathbb Z/16\oplus(\mathbb Z/2)^4$ at 2. IWX is Isaksen–Wang–Xu, arXiv 2001.04511v3.

| | Hypothesis | Source | State |
|---|---|---|---|
| 1 | eight classes survive, in the filtrations 5, 10, 11, 13 (three), 14, 15 | rows of Lin–Wang–Xu | read by two workers |
| 2 | $2$ goes $13\to14\to15$; the other classes of 10 and 13 have lifts of order 2 | rows, to be stated literally | read by two workers |
| 3 | some $z$ in filtration 11 has $2z$ detected by $P^2h_6d_0$ | Burklund–Isaksen–Xu, arXiv 2408.00987v1, Remark 3.30; it is "modulo a possible error term", which is zero classically because stem 93 has nothing in filtration 19 | read; the last step is ours |
| 4 | $2\langle\theta_4,2,\theta_5\rangle=\langle2,\theta_4,2\rangle\theta_5$ | the shuffle in the proof of IWX Prop. 7.16 | read |
| 5 | $\tau\eta\theta_4\in\langle2,\theta_4,2\rangle$ | IWX Cor. 6.2 | read |
| 6 | $\theta_4\theta_5=2w$ | IWX Lemma 5.83, which needs $\theta_5\in\langle2,\theta_4,\theta_4,2\rangle$ | read |
| 7 | $2\theta_5=0$ for *the same* $\theta_5$ | Burklund–Xu, arXiv 2302.11869, citing Wang–Xu 2017, Cor. 1.10 | read since ([`stems-push.md`](../proofs/stems-push.md) §2) |
| 8 | an element of the bracket is detected by $h_1g_3$ | IWX Lemma 5.65, the indeterminacy in the cofibre of τ, and our motivic table | the repair of the indeterminacy is ours |

From 4 to 7 the kernel would check $2y=\tau\eta\theta_4\theta_5=\tau\eta\cdot2w=0$: two lines. From 1 to 3 and 8 it would check a filtered group with one $\mathbb Z/16$: nothing new, a variant of `FilteredGroups.lean`. Two remarks:

- **It would make one thing visible**: in 4, 6, 7 and 8 Lean needs one variable $\theta_5$. The question whether all sources mean the same element, today a remark under "residual", becomes a hypothesis with a name.
- **The brackets can be avoided.** Lean has no Toda brackets for `StableStem` (we found none, and no product on it either; both would have to be defined). The hypothesis can be "some $y$ detected by $h_1g_3$ has $2y=\eta\theta_4\theta_5$". Then the bracket argument is outside Lean, and it is the hard part.

So a conditional proof of 93 checks the easy half. It exists now (§18), with the brackets replaced by maps from and to $S/2$ as in the second remark.

## 8. Rules, if this is continued

1. A row of a table is a hypothesis with its literal content. A reading of rows is a lemma, or a hypothesis of its own with a name.
2. Hypotheses about elements of the homotopy group before hypotheses about pages.
3. One variable for one object, also across sources.
4. With every conditional theorem come a model of the hypotheses and, where the count allows another group, a model with that group.
5. The word "conditional" stands in the docstring and wherever the theorem is mentioned. No key in `lean/proved.txt`.

## 9. Open

- A review of the inputs in §3.1 by a person; the products of the table were not recomputed for this note.
- The positive use of X on a known stem.
- §10, §12, §13: the reading of the double rows and of the rows with a jump in homotopy is a hypothesis.

## 10. The stem 110 at 2, and the whole stem

`twoPrimary_stableStem_110` in `TwoPrimary110.lean`. LWX is Lin–Wang–Xu, arXiv 2412.10876v2 and the tables of Zenodo 14875701; a script read the rows from the files, and a test compares the list in Lean with the file if it is there.

| | Input (name in Lean) | Kind | Source | Read here |
|---|---|---|---|---|
| 1 | the 73 lines of the stem 110, twelve of them permanent (`HasRows`, `rows110`) | table | LWX, `S0_AdamsE2_ss.csv`; the number of classes in each filtration is also that of our own table (test) | yes |
| 2 | convergence (`ConvergesTo`) | standard | – | – |
| 3 | two multiplications by 2: filtration $10\to11$ and $18\to22$ (`Doubles`) | table | LWX, `cofseq_S0__C2__S0.csv` | yes |
| 4 | exactness of $\pi_{110}(S)\xrightarrow2\pi_{110}(S)\xrightarrow i\pi_{110}(S/2)$ (`CofibreRows.exact`) | standard | – | – |
| 5 | ten rows for $i$ (`imageRows110`, `Reading.row`) | table | the same file | yes |
| 6 | the targets of these rows are not hit in $S/2$ (`Reading.not_hit`) | table, and a line of ours | LWX, `C2_AdamsE2_ss.csv`: level 9000 at all ten; the only open differential that could come in ends in filtration 20 or higher, the targets are in 18 or lower | yes |
| 7 | an element of filtration at least 22 is not zero in $\pi_{110}(\mathrm{tmf})$, a group killed by 4 (`TmfDetection`) | print; the filtration is ours | Bruner–Rognes, Prop. 11.83 and Table 9.4: the image of $\bar\kappa\{w\}^2$ is twice a generator of $\mathbb Z/4$; $4+9+9=22$ | yes, by the fresh reader (§11); a worker of the push has a second way by LWX's tmf tables |

*The deduction.* The order is $2^{12}$ (1, 2). $2\pi=\ker i$ (4) and $|\operatorname{im}i|\ge2^{10}$ (5, 6), so $|2\pi|\le4$; the two doubles are different and not zero (3), so $|2\pi|=4$. Left are $(\mathbb Z/2)^8\oplus(\mathbb Z/4)^2$ and
$(\mathbb Z/2)^9\oplus\mathbb Z/8$. In the second, the element of filtration 22 is four times another and dies in tmf, against 7.

*What writing it down found.* The atlas's note on this entry says that the ten other classes lift to $S/2$. For the class (110,15) the file does not say so: its row has the source `[NULL]`, and the class of $S/2$ in (111,15) has an open $d_5$.
The proof uses the ten rows for $i$ instead, which are complete. The sentence can be repaired by hand: twice an element $x$ on (110,15) has filtration above 15, and the only double there that is not zero is $2z$, with $z$ on (110,18). So $2x=0$ or $2(x-z)=0$, and $x-z$ also lies on (110,15). The value is not affected; the
note of the entry should be reworded.

*Checks.* `exists_model_twoPrimary_110`: the inputs do not contradict each other. `exists_model_order_eight`: without 7 they allow $(\mathbb Z/2)^9\oplus\mathbb Z/8$ in a model with all other inputs. `exists_hasRows`: *every* list of rows has a model, so no
wrong row can be noticed by a contradiction. Sixteen wrong inputs, run once on copies of the file:

| Change | The proof |
|---|---|
| extra permanent row at 12 | breaks |
| one permanent row less (8) | breaks |
| (28, hit by d4) read as permanent | breaks |
| (16, supports d3) read as permanent | breaks |
| without the row (7, hit by d2) | holds |
| without the row (34, supports d4) | holds |
| image row of 15 missing | breaks |
| image row of 17 missing | breaks |
| image row of 17 with jump 0 | holds |
| double from 10 missing | breaks |
| double from 18 not in 22 | breaks |
| double from 18, z of any filtration | holds |
| targets may be hit in S/2 | breaks |
| no exactness | breaks |
| tmf: detected element of filtration 18 | breaks |
| tmf: target not killed by 4 | breaks |

A row that is not permanent does not matter for the count, as the lines "without the row" show; that is as it should be, since only the permanent ones carry the group.

*The whole stem* (`stableStem_110` in `Stem110.lean`): the conclusion is word for word the statement of the entry `classical_stable_pi_110`. Its hypotheses are the seven above, those of §3 for 110, and that no element has
prime order $p\ge5$ (Ravenel, Theorems 1.1.13 and 1.1.14; the second reaches to the dimension $3pq-6$, which is 114 for $p=5$).

## 11. The reader: all stems with complete rows

`Reader.lean` has the theorem, `CompleteStems.lean` the stems; `scripts/conditional_stems.py` writes the second from the files of LWX and says in its head what *complete* means.

**The theorem.** Three lists for a stem: the lines of the spectral sequence, the rows for $i\colon S\to S/2$, the rows for the multiplication by 2. The number $N$ of permanent lines gives the order $2^N$. The rows for $i$ give $|2\pi|\le2^h$, for $h$ doubles. If the
doubles form one tower, it gives an element that $2^h$ does not kill, and the group is $(\mathbb Z/2)^{N-h-1}\oplus\mathbb Z/2^{h+1}$. Without doubles it is $(\mathbb Z/2)^N$.

**The condition on a tower.** Every step but the first has to raise the filtration by exactly 1. The row of the second step speaks of *some* element $z'$ with the given class. The double $2z$ of the first step has the same class, and differs from $z'$ by something of higher
filtration. If the step has length 1, twice that difference lies above the target, because 2 raises the filtration. If it is longer, it may not.

**Result up to stem 126.**

| | Stems |
|---|---|
| complete rows | 71: 1 to 62 without 23, then 64, 65, 74, 75, 76, 81, 84, 88, 89 and 110 |
| the reader gives the group | 65: 38 without doubles, 27 with one tower |
| these are the groups of the atlas | 65 of 65 (a test in the repository) |
| several towers; only order and bound | 45, 47, 51, 74, 81, and 110 with tmf in §10 |

- The agreement tests our reading of the files, not LWX: how far their tables were made to fit the literature we did not check. For the stem 84 the atlas's value is itself a conclusion of ours from the same files, so there it tests nothing.
- **The stem 45 is a warning.** The doubles are $3\to4$ and $5\to6\to7$. Read naively, as chains, they give $\mathbb Z/4\oplus\mathbb Z/8\oplus(\mathbb Z/2)^2$. The group is $\mathbb Z/16\oplus(\mathbb Z/2)^3$. The rows allow both: twice an element of filtration 3 has the class in 4, and four times it can still have
  the class in 6. So with several towers the rows of 2 alone are not enough, even in a stem where nothing is open. In Lean `exists_model_stem45` is the naive group.
- For the five stems we looked, by a script that ran once, at all groups that sums of random terms of higher filtration produce: 45, 47, 74 and 81 leave two groups, 51 leaves three. The known one is among them each time.

**A mistake on the way.** In the first version of `Hypotheses` the field `next` asked that every row end where the next one begins. For the stems with several towers this is false, so their theorems would have been true for the empty reason. No proof failed. It was found in
rereading, and it is why `exists_model` now covers every table of the file, not only one stem.

**The inputs as cards.** `conditional-inputs.yaml` has one record for each hypothesis of the theorems on 109 and 110 and of the reader: the claim in words, its kind, sources, and the result of a reading. `scripts/conditional_cards.py` adds the Lean statement and writes
[`conditional-inputs.md`](conditional-inputs.md). A reading is tied to a fingerprint of the statement; after a change the card says that it is out of date.

**What the reading found** (2026-12-26; a fresh agent with the sources and without our notes): of 21 cards 16 confirmed, 5 confirmed in part, none refuted.

- *An error of ours:* the table for the stem 110 has 73 lines. We had written 68 in every description. The list in Lean was right, and no proof changes.
- *Three places were missing* for the convergence: the cited theorems do not say that the group and its filtration are finite.
- *The products carry more than we said.* In the four differentials at 3 print gives the differential of a generator. That the multiples we use are not zero is only in the atlas's own table of products; so is the independence of the two classes in the stem 109. For these the
  table is an input, and we found no second source in print for the stems 107 to 111.
- *Linked doubles:* that a row begins in the filtration in which another ends does not make it the same class; in the stem 127 of the files it is another one. The program compares the classes in each stem.
- *Bruner–Rognes* was opened: Proposition 11.83 names the degree 110, and the filtrations 4 and 9 are in their Table 11.3.

Not read again: the rows of the 70 stems, which only the program has read, apart from samples in the stems 15 and 31. The reader is a language model of the same kind as the author, so this is no independent expert.

## 12. The reading of a row as a theorem

Until here "this row says that in homotopy" was a hypothesis (`Reading.row`, `Reading.not_hit`). `Detection.lean` and `MapOfStems.lean` prove it for the rows of jump 0.

**What is proved.** TauCeti has converging spectral sequences and their maps. On this basis:

1. TauCeti's convergence gives our `ConvergesTo`, if the filtration is finite and the groups on page 2 are finite (`ConvergingStem.convergesTo`).
2. *Detection:* $a\in E_2^{n,s}$ detects $y\in F^s$ if both have the same class in $F^s/F^{s+1}$. A map of converging sequences carries this over (`Detects.map`).
3. If $a$ detects $y$ and $f_*(a)$ is not hit, then $f(y)\ne0$ (`Detects.map_ne_zero`). For $S\to S/2$ this is the rule of the stem 86: then $y$ is not twice another element (`not_two_dvd`).
4. So the rows of jump 0 bound the image of $i$ from below (`MapRows.reading`), and the reader of §11 and the proof for 110 run on facts about page 2.

**The hypotheses for a stem now** (`StemTable.MapHypotheses`, `Stem110Map`):

| | Hypothesis | Kind |
|---|---|---|
| 1 | $S\to S/2$ gives a map of converging spectral sequences with finite filtrations; exactness (`CofibreMap`) | standard; no source looked up |
| 2 | the lines of the stem (`HasRows`) | table |
| 3 | rows of jump 0: the target is $i_*(a)$ on page 2 for a permanent cycle $a$ (`MapRows.row`) | table, **and computed again**, see below |
| 4 | no combination of the targets is hit in $S/2$ (`MapRows.not_hit`) | table |
| 5 | rows with a jump: the target detects some $i(y)$ (`MapRows.jump`) | table, a statement about homotopy |
| 6 | the multiplications by 2 (`Tower`, `Doubles`); 2 raises the filtration (only in the reader) | table, about homotopy; standard |
| 7 | for 110: the detection in tmf | print, as in §10 |

Of the 195 rows for $i$ that are used, 174 have jump 0: 165 in the 70 stems and nine of the ten in 110. In 51 of the 70 stems there is no row with a jump.

**Hypothesis 3 against the relations.** The data set has no table of $i_*$. But $i_*(a)$ is $a$ times the bottom cell of $S/2$, and the data set has the relations. `scripts/conditional_map.py` reduces the product and compares. In all 174 rows of jump 0 the target is
exactly $i_*(a)$. In the 21 rows with a jump $i_*(a)$ is zero or hit, as it must be. So our reading of "jump 0" is right for the rows that are used. The relations are from the same data set; only the map is computed by us.

**What it changes for the stem 86.** The mistake of §5 was to write a row down as a statement about homotopy. For a row of jump 0 there is now one form only, that of page 2, and "not hit" is a field of its own. Without this field `MapRows.reading` breaks. The example with a hidden extension in
`CofibreImage.lean` is still one position given by hand, not two spectral sequences; `CofibreMap.position` shows that every map of converging sequences gives such a position. The stem 86 itself is not done; its argument uses a row of jump 1.

**Models.** Every filtered map of finitely filtered groups is the limit of a map of converging sequences (`realizeMap`). With this the new hypotheses have a model for each of the 70 stems and for 110 at 2 (`StemTable.exists_map_model`, `exists_model_stem110Map`).

**Wrong inputs** (run once on copies of `MapOfStems.lean`):

| Change | The proof |
|---|---|
| `not_hit` missing: only the image on page 2 | breaks |
| `row` with an $a$ that is not a permanent cycle | breaks |
| a row with a jump without its statement on homotopy, or with $i_*(a)=0$ instead | breaks |
| fewer targets than rows | breaks |
| exactness in one direction only | breaks |
| the rule of the stem 86 with $i_*(a)\ne0$ instead of "not hit" | breaks |
| `J_eq_bot` missing | holds |

The last field is not needed by a proof. It forbids entering a row of jump 0 under `jump`, that is as a statement about homotopy.

**What stays open.** The multiplications by 2 could in principle be read in the same way, from the row for a map of degree 0 that raises the filtration; not looked into.

## 13. The stem 109 at 2, and the whole stem

`twoPrimary_stableStem_109` and `stableStem_109` in `TwoPrimary109.lean`: $(\mathbb Z/2)^4\oplus\mathbb Z/4$ at 2, and with §3 the statement of the atlas entry `classical_stable_pi_109`. IWX is Isaksen–Wang–Xu, arXiv 2001.04511v3 and the tables of Zenodo 6987227.

**What is different here.** The table of LWX leaves one differential of the stem open: $d_5$ on the class $D_{11}$ in filtration 5. Our argument says that it is not zero. In Lean this is a theorem (`OverC.diff_ne_zero`), not a hypothesis.

**The hypotheses at 2** (`Stem109Two`):

| | Hypothesis | Kind | Source |
|---|---|---|---|
| 1 | the 67 lines of the stem, but nothing about $d_r$ on filtration 5 for $r\ge5$ (`HasRowsExcept`, `rows109`) | table | LWX, `S0_AdamsE2_ss.csv` |
| 2 | the $d_2$ out of $(108,9)$ is injective (`diff_108`) | table | the same file |
| 3 | maps of spectral sequences $E\leftarrow M\to T$: from the sphere over $\mathbb C$ in weight 57 to the classical sequence, and to the cofibre of τ (`OverC.ρ`, `OverC.q`) | standard | IWX §1.1.2 (p. 3) |
| 4 | over $\mathbb C$, page 2, weight 57: order 2 at $(109,5)$, zero at $(108,8)$; no τ-torsion at $(109,5)$, $(108,7)$, $(108,9)$, $(108,10)$; no multiple of τ at $(109,5)$ | table | ours, `data/ext/motivic-c-large.csv.gz` (a test compares) |
| 5 | in the cofibre of τ: order 2 at $(109,5)$, and $d_5\ne0$ there (`OverC.card_T`, `OverC.diff_T`) | table; print for its meaning | IWX, `algNovikov-E2.csv`, line 4748; that this is the Adams spectral sequence of the cofibre is a theorem of Gheorghe–Wang–Xu, Theorem 8.3 (p. 63) of arXiv 1809.09290v3, quoted in IWX (pp. 3, 25) |
| 6 | the map $S/2\to S^1$ and exactness (`LiftMap`) | standard | convergence and finiteness: Ravenel 2.1.1, 2.1.12, 3.4.5; that the map of spectra gives a map of the sequences: no page found |
| 7 | its four rows of jump 0, in the filtrations 8, 9, 10, 10 (`lifts109`) | table, **and computed again** | LWX, `cofseq_S0__C2__S0.csv`; `scripts/conditional_map.py` |
| 8 | one multiplication by 2, from filtration 13 to 15 (`tower`) | table, about homotopy | the same file |

The whole stem needs also the hypotheses of §3 for 109 at 3, and that no prime $p\ge5$ occurs.

**The deduction of $d_5(D_{11})\ne0$.**

1. $D_{11}$ reaches page 5 over $\mathbb C$: $d_2$ is zero because $M\to E$ is injective at $(108,7)$ and the classical $d_2$ is zero; $d_3$ has the target zero; the target of $d_4$ is gone after page 2, by hypothesis 2.
2. $M\to E$ stays injective at $(109,5)$ and $(108,10)$ up to page 5, because classically nothing hits these places before (`injective_succ`). The same for $M\to T$ at $(109,5)$.
3. So $M$ and $T$ have the same group of order 2 there on page 5. The $d_5$ of $T$ is not zero, so that of $M$ is not, and by injectivity at $(108,10)$ that of $E$ is not.

**The group.** The order is $2^6$. The image of $S/2$ is the subgroup of the elements killed by 2; it has four classes by 7, and contains $F^{15}$, of order 2. So it has at least $2^5$ elements, and $|2\pi|\le2$. The multiplication 8 is not zero, which leaves
$(\mathbb Z/2)^4\oplus\mathbb Z/4$.

**Why not the rows for $S\to S/2$, as for 110.** In $S/2$ the class in $(110,5)$ has an open $d_4$, which could hit one of the targets. In the map to the top cell the targets are in the sphere, where nothing open can hit them. A choice of the route with complete rows, as rule 8 of the plan says.

**Models.** `exists_model_stem109Two`: the hypotheses at 2 do not contradict each other. `exists_hasRowsExcept_diff_eq_zero`: there is a spectral sequence with the table in which $d_5(D_{11})=0$. So the table does not decide it, and 3 to 5 are needed. Neither is the Adams spectral sequence.

**The rows against the relations.** The images of the four lifts on page 2, computed from the relations of LWX, are the named targets; they are independent and nothing in their filtrations is hit. This takes the names of the generators of $S/2$ in the data set for granted (a generator $x[1]$ goes to $x$).

**Wrong inputs** (run once on copies of `TwoPrimary109.lean`). The proof breaks without any one of: each of the orders in 4 and 5; injectivity at each of the four places; no multiple of τ; the $d_5$ of $T$; hypothesis 2; each direction of the exactness; one of the four lifts; the multiplication by 2.
So it uses all of them. That it breaks does not show that no other proof could do without.

**What stays open.** The $d_5$ of the cofibre is machine data, beyond the stem 90 to which Isaksen, Wang and Xu worked by hand, and the multiplication by 2 from 13 to 15 has one source, whose proof we could not check (§14). The atlas's own program for the cofibre of τ (`algnov`, a run to the stem 120) has the same $d_5$, from $(109,5)$ to $(108,10)$ in weight 57; the table in the repository, `mod-tau-2.json`, ends at the stem 96. The argument stays ours and unrefereed; what Lean adds is that it has no gap between these
hypotheses and the group.

## 14. The second reading of the cards

2026-12-26: another fresh agent, with the sources and without our notes, read the 19 cards that were new in §12 and §13. All 19 are confirmed, none refuted. For a table this means: the table says it, and Lean says the same. It does not mean that the table is right.
No Lean statement changed. What it found:

- **`map-rows` asks for more than the source says.** Formula (3.4) of LWX gives a target only modulo boundaries; Lean asks for equality on page 2. The equality holds in all 174 rows and the four of §13, by our computation and by the reader's own program, not by the source.
- **Rows with a jump, and multiplications by 2:** what an extension says about elements is Proposition 2.5(1) of the companion paper of Lin, Wang and Xu (arXiv 2412.10879v2, p. 8). We had cited only the notation.
- **`moore-map` needs $n\ge1$.** In the stem 0 the group is $\mathbb Z_2$ and the filtration infinite. No theorem uses the stem 0.
- **The cofibre of τ:** Theorem 8.3 of Gheorghe–Wang–Xu is an isomorphism of tri-graded spectral sequences, so it covers the differentials. The file is graded as the Adams sequence, so its $d_5$ is the $d_5$ we use. Of 1127 targets that the reader could match by name, two do not fit
  this grading; not looked into. The row `DD11` fits.

Not checked: the proof of the multiplication from 13 to 15 (the published list of machine proofs names a rule and no details); whether the tables are right; Theorem 4.13 of Gheorghe–Wang–Xu, on which their 8.3 rests. No page was found that states as a theorem that
a map of spectra gives a map of the Adams sequences; it is immediate from the construction. That the sequences in Lean are the actual ones is said only in comments (§1). The reader is a language model of the same kind as the author.

## 15. The 3-primary stems 109 to 158

`threePrimary_stem` in `ThreePrimaryRange.lean`: for each stem $n$ from 109 to 158 the 3-primary part of $\pi^s_n$ is $\mathbb Z/3^k\oplus(\mathbb Z/3)^m$, with $k$ and $m$ from one list (`plans3`), if the hypotheses below hold. The values are those of the ledger in
[`stems-push.md`](../proofs/stems-push.md) §7. No whole stem follows beyond 110, since the 2-primary parts are not known there; the primes from 5 on are not treated.

**The hypotheses.**

| | Hypothesis | Kind | Source |
|---|---|---|---|
| 1 | the orders on page 2 at 214 places in the stems 108 to 159, and that all others there are trivial (`Holds.order`) | table | `data/ext/adams-novikov-3.json` (a test compares); filtration 1: Ravenel 5.2.6, p. 160, and 1.1.13, p. 5 |
| 2 | 89 differentials that are not zero, with ranks (`Holds.rank`) | 77 from print by linearity and our table of products; **12 ours** | each with its reason in [`conditional-three-primary.csv`](conditional-three-primary.csv) |
| 3 | 22 differentials that are zero, on groups of permanent cycles (`Holds.zero`) | print, table | the same file |
| 4 | 3 kills page 2 from filtration 2 on, but for three places; filtration 1 and $(141,3)$ are cyclic | table; print | the exponents in the same table; Ravenel 5.2.6 |
| 5 | convergence | standard | as in §3 |
| 6 | in 15 stems the classes of a lower filtration are detected by elements killed by 3 (`Extensions.lifts`) | ours, from print | the same file |
| 7 | in 7 stems a generator of the image of $J$ has the order of its class (`Extensions.split`) | print | Ravenel 5.3.7(a), p. 167 |

In 30 of the 50 stems 6 and 7 ask for nothing.

**What Lean deduces.** All other differentials in the range are zero: the source or the target is gone by then, or the target supports an injective differential and $d\circ d=0$ (`Holds.card_range`). So a list is complete or Lean says that it is not. Then the orders on the last
page (`Holds.card_page`), and the group (`Holds.nonempty_addEquiv`), at any prime. A later page is a quotient of a subgroup of an earlier one, so "cyclic" and "killed by 3" pass from page 2 to the last page; this gives $\mathbb Z/27$ in the stem 141 with no input on extensions.

**What it does not do.**

- The 89 differentials are inputs. That most of them are products of six printed ones with permanent cycles is said in the file, not proved in Lean; it would need the multiplicative structure. So the long chain of consequences, for which this package was planned, is only half here: Lean does the counting, not the propagation.
- The twelve lines of ours: six by division (the differential of a multiple is known), three by the product rule with $\beta_{3/3}$, three by a count of ranks. They are at (112,4), (122,2), (123,5), (129,3), (130,2), (130,6), (132,4), (133,3), (140,8), (143,5), (150,10) and (153,7).
- Many products use classes other than $\alpha_1$ and $\beta_1$. They come from a longer run of `oddnov` that is not in the repository, so the reasons cannot be recomputed from the repository alone.
- **Stem 129.** A published theorem implies more than our $\mathbb Z/3$ (`proofs/stems-push.md` §7). Lean does not decide this: it says that the hypotheses give $\mathbb Z/3$.

**Checks.** *Model:* one spectral sequence has all the properties and converges in all 50 stems to the groups of the theorem, with 6 and 7 (`exists_model_range`); it is not the Adams–Novikov spectral sequence. *Control:* the same one converges to $\mathbb Z/9$ in the stems 110 and
111 (`exists_model_range_zmod_nine`), so 6 and 7 are needed. *Wrong inputs:* without any one of the 89 or of the 22 differentials the table is not complete (a test tries each). *Against other tables:* the stems 108 to 111 agree with the list typed by hand for §3, and in no
stem does more survive than the atlas's table allows from the printed differentials alone. The groups were compared once with the report of the ledger: 49 agree, and for 129 the report had left the conflict open. This compares two readings of one ledger; it is no second source.

**The second reading** (2026-12-26). A fresh agent, with the sources and the raw tables and without our notes, read the eight new cards. All eight statements hold, given the products in the table of $E_2$; no Lean statement changed. What it found wrong was in our reasons:

- **(119,5):** the two classes we named, $\beta_{3/2}x_{81}$ and $\alpha_1\beta_1x_{106}$, are proportional, so they did not cover the group. It is $\beta_1$ times $(109,3)$, whose classes have order 3.
- **(154,2):** we ascribed the order 3 of $\beta_{10}$ to Behrens and Pemmaraju, whose corollary gives only a permanent cycle. It follows from $\alpha_1$: three times the element could only lie in filtration 6, and there $\alpha_1$ is injective into the group at $(157,7)$, which survives.
- **Six, not eight,** printed differentials are used, and a citation named the wrong paper. In nine lines the list did not say why the rank is exact.

It also solved for all $d_5$ of the range at once, from five printed ones, and found the ranks of the list. *Still open:* the products in $E_2$ come from one program; the zeros at (153,3), (154,2) and (157,3) rest on Wan's preprint of 2026 and on Behrens–Pemmaraju, which nobody here has read in full. The reader is a language model of the same kind as the author.

## 16. The stem 108

`stableStem_108` in `TwoPrimary108.lean`: $(\mathbb Z/2)^3\oplus\mathbb Z/3$, the statement of the atlas entry `classical_stable_pi_108`, if the hypotheses below hold. The argument is that of `proofs/stems-push.md` §12 and §15.

**What the table leaves open.** LWX have 53 lines in the stem 108. The class $h_0x_{108,6}$ in filtration 7 is open from $d_4$ on. And of the two classes in filtration 10, which the table calls permanent, the open $d_5$ on $D_{11}$ (§13) hits a combination.

**The hypotheses at 2** (`Stem108Two`):

| | Hypothesis | Kind | Source |
|---|---|---|---|
| 1 | page 2 of the stem, and the differentials out of it, but nothing about $d_r$ on filtration 7 for $r\ge4$ (`card_two`, `card_out`, `rest108`) | table | LWX, `S0_AdamsE2_ss.csv` |
| 2 | the lines of the stem 109 and the facts over $\mathbb C$ (`rows_109`, `overC`) | as in §13 | as in §13 |
| 3 | the map $S/2\to S^1$, with its rows of jump 0 in the filtrations 6 and 13 (`map`, `lifts108`) | standard; table, **computed again** | LWX, `cofseq_S0__C2__S0.csv`; `scripts/conditional_map.py` |
| 4 | both classes in filtration 10 come from $S/2$ (`ten`): one row of jump 0, computed again, and one with a jump | table; the jump is about homotopy | the same file |
| 5 | two steps of the Adams tower with the multiplication by 2: squares and exactness (`DoublingStep`) | standard | Ravenel pp. 42–44, 51 for the tower; the multiplication by 2: below |
| 6 | how $h_0a$ and $d_2(a)$ are read in the tower (`DoublingStep.reads`, `DoublingStep.lifts`) | **ours**, from standard facts | the proof in `proofs/stems-push.md` §12 |
| 7 | one class of $S/2$ in $(108,8)$, with $d_5\ne0$ (`card_moore`, `diff_moore`) | table, one machine proof | LWX, `C2_AdamsE2_ss.csv`, level 9995 |

At 3: the hypotheses of §3, and that $d_9$ from $(108,4)$ to $(107,13)$ is zero, since the class is the product $\beta_2\beta_{6/3}$ (`D9Zero`). For the whole stem also nothing at $p\ge5$.

**What Lean deduces.**

1. *The differentials into the stem 108* are not hypotheses. They are those out of the stem 109 (`rows_agree`, `card_in`), and the open one there is not zero by `OverC.diff_ne_zero`. So one of two classes in filtration 10 is left; which one stays unknown.
2. *$h_0x_{108,6}$ is not a permanent cycle* (`DoublingStep.eq_zero`). Let $y$ be the boundary of a lift of $a=x_{108,6}$ in the tower. If $h_0a$ detected an element, then $2y=0$; so $y$ would lift to $S/2$, and the class over $d_2(a)$ would be a permanent cycle, against 7. The computation $2y=0$ is in Lean;
that the classes stand for these elements is 6.
3. *The length of its differential is not needed* (`HasRowsExcept.exists_hasRows`). `proofs/stems-push.md` says $d_4$; the theorem does not use it.
4. *The order* is $2^3$, from filtrations 6, 10 and 13. *The group:* the image of $S/2$ is what 2 kills, and it reaches every class that is left. In filtration 10 this holds because both classes lift (`FilledRows.classes_eq_top`), whichever combination is hit.

**Models.** `exists_model_stem108Two`: the hypotheses at 2 do not contradict each other; one spectral sequence has the tables of both stems. In it no class at $(108,7)$ is a permanent cycle, so `reads` holds for a trivial reason and the model does not test it.
`exists_rows108_permanent`: another spectral sequence has the table of the stem 108 and a permanent class in filtration 7. So the table does not decide the order, and 5 to 7 are needed.

**What it does not do.** It gives no evidence for 6 or 7. The atlas's entry names the same weak points: the lemma is ours and unrefereed, and it rests on one machine-proved differential. The Adams tower is not defined in Lean, so `DoublingStep` speaks of some groups and maps with these properties.

**The multiplication by 2 on the tower** (proof by the reader of the cards). Let $j:I\to S$ be the fibre of $S\to H\mathbb F_2$, and $S_s=I^{\wedge s}$, where the maps of the tower remove the last factor. The map 2 is zero in $H\mathbb F_2$, so it lifts to $t:S\to I$. Let $t$ add a factor in front. Then it commutes strictly with the maps of the tower, so it is a map
of cofibre sequences, and the squares of `DoublingStep` commute. Adding in front and then removing the last factor is multiplication by 2, because the two maps $I\wedge I\to I$ are homotopic: their difference lies in $H^{-1}(I\wedge I;\mathbb F_2)=0$.

**The second reading** (2026-12-26). A fourth fresh agent, with the sources and the raw tables and without our notes, read the nine new cards and the stem 108 in the card on primes from 5 on. None is refuted, and no Lean statement changed. It proved `reads` and `lifts` for itself. What it found:

- **`lifts-108-two` is confirmed in part.** That nothing hits $(108,13)$ does not follow from the table of LWX, which would allow a $d_8$ on $D_{11}$. It needs $d_5(D_{11})\ne0$, a hypothesis of the same theorem; the card says so now.
- **The places we had named in Ravenel for `tower-step`** did not support it. They are replaced, and the proof is above.
- **`reads` needs that $h_0x_{108,6}$ is the only class but zero in $(108,7)$.** It is. For another stem this has to be checked.
- **Two second reasons.** The class of $S/2$ in $(108,8)$ is no permanent cycle also because $h_2$ times it is the image of $x_{111,9,2}$, whose $d_5$ is not zero in the sphere (§12 of `proofs/stems-push.md` says the same). And $d_9=0$ at 3 also because its target is gone from page 6 on.

**The machine proof of $d_5(x_{111,9,2})=h_2x_{107,13}$, traced** (2026-12-27; Table of Proofs of LWX, by row number). It is short, but for one step:

1. *In $S/2$:* the class in $(124,12)$ over $x_{123,12}+h_0^2h_6[B_4]$ has $d_3=i(h_4x_{108,14})$ (row 530024, by naturality from $C(\nu,\sigma)$).
2. *In the sphere:* $d_3(x_{124,9}+h_0x_{124,8})=x_{123,12}$ (row 720347, by naturality from $C(\sigma^2)$). There 64 values in $(138,12)$ are possible, zero among them, and the program excludes 63, one by one, nearly all by products with permanent classes (rows 720283 to 720345). This is the step we did not follow in detail.
3. *The generalized Leibniz rule* with multiplication by 2 gives from both $d_5(h_0x_{124,9}+h_0^2x_{124,8})=h_4x_{108,14}$ (row 2411723; the row says that there is no crossing. The class $h_0^2h_6[B_4]$ in 1, which 2 does not have, is hit by a $d_5$).
4. *In $C(\sigma,\nu)$*, with cells in $0,8,12$, let $h_1[12]$ be the class in $(13,1)$; it is a permanent cycle. The product $h_1[12]\cdot x_{111,9,2}$ is $h_0x_{124,9}+h_1x_{123,9}$ on the bottom cell, which differs from the class of 3 by a boundary of $d_2$.
So its $d_5$ is $h_4x_{108,14}$, not zero there on page 5; hence $d_5(x_{111,9,2})\ne0$ (row 2419584).
5. *The value:* of the three classes in $(110,14)$ one is hit by a $d_3$ and one supports a $d_3$; $h_2x_{107,13}$ is left (row 2419585).

For the class of $S/2$ in $(108,8)$: $h_2$ times it is $i(x_{111,9,2})$, and $i(h_2x_{107,13})$ is not hit before page 5 in $S/2$. We computed both products again, from the relations of the data set. *Still open:* the rows behind 1 and 2, and the tables themselves. The reader is a language model of the same kind as the author.

**Wrong inputs** (run once on copies of `TwoPrimary108.lean` and `DoublingLemma.lean`; the unchanged copies pass). The proof breaks without any one of: the lifts of 4; the orders and the differentials of 1; the table of the stem 109; the facts over $\mathbb C$; the step of the tower;
each of the two facts of 7; each of the two lifts of 3; the zero $d_9$ at 3; and, in the lemma, each square, each exactness and each reading. It also breaks if the class in filtration 7, or both classes in filtration 10, are entered as permanent. As in §13, this shows that our proof uses them all, not that no other proof could do without.

## 17. The stems 105 and 106

**105** (`TwoPrimary105.lean`, `stableStem_105`): $(\mathbb Z/2)^6$. LWX leave one differential into the stem open, a $d_{12}$ or longer on $C_1$ in $(106,6)$, and do not say whether an element is divisible by 2. What Lean deduces:

1. *$C_1$ is a permanent cycle.* In the cofibre of $\sigma$ its image detects $\tilde\nu Y$, for $Y$ on $h_2g_3$ in the stem 95; after a change of $Y$ and a correction in higher filtration this element comes from the sphere. So the order is $2^6$.
2. *$2\sigma u=0$* for an element $u$ of the stem 98, by comparing $2u$ with its product with $\nu$. So $\sigma u$ lifts to $S/2$, and the lift makes the open class of $S/2$ in $(106,9)$ permanent.
3. *Nothing is divisible by 2.* A double could only lie on the class in filtration 21, whose image in $S/2$ would then be zero; nothing hits it.

The weakest inputs are ours, from tables over $\mathbb C$: that $h_2g_3$ and $h_1x_{94,8}$ in the stem 95 are permanent.

**106** (`TwoPrimary106.lean`): $\mathbb Z/4\oplus(\mathbb Z/2)^k$ at 2, with $k=2$, $3$ or $4$. $C_1$ is permanent as before. An element that 2 kills lies in $F^7$, since its lift to $S/2$ would otherwise lie on a class with a $d_2$. So exactly one summand is $\mathbb Z/4$.
Whether the classes in filtration 12 and 15 are hit is open; there is a model for each $k$. The atlas's entry says only that the group contains a $\mathbb Z/4$; that exactly one summand is $\mathbb Z/4$ and the others are $\mathbb Z/2$ is more, and rests on the inputs of the theorem.

## 18. The stems 86, 93, 94, 96 and 102

Each has its own file `TwoPrimary‹n›.lean` with the hypotheses, a model in `TwoPrimary‹n›Model.lean`, and the whole stem in `WholeStems.lean`, where the conclusion is the statement of the atlas entry.

| Stem | At 2 | What Lean deduces | The weakest inputs |
|---|---|---|---|
| 86 | $(\mathbb Z/2)^4\oplus(\mathbb Z/8)^2$ | by counting alone: $\lvert G\rvert=2^{10}$, $\lvert2G\rvert=2^4$, $\lvert4G\rvert=2^2$ | an element of order 2 in filtration exactly 7 (ours, from print and tables over $\mathbb C$); without it Isaksen–Wang–Xu leave a second group |
| 93 | $\mathbb Z/16\oplus(\mathbb Z/2)^4$ | an element of $\langle\theta_4,2,\theta_5\rangle$ has order 2, without brackets; $8z\ne0$ for $z$ in filtration 11 | that this element lies on $h_1g_3$ (ours); it rests on a sentence without proof in IWX Lemma 5.65 |
| 94 | $\mathbb Z/4\oplus(\mathbb Z/2)^5$ | the class $D$ survives and carries $\eta^2u$ with $2u=0$, so it is divisible by 2 (`eta_eta_mem_multiples`, from $2=i\eta q$ on $S/2$) | $h_2g_3$ and $h_1x_{94,8}$ permanent, as for 105 |
| 96 | $\mathbb Z/8\oplus(\mathbb Z/4)^2\oplus(\mathbb Z/2)^3$ | $\lvert2G\rvert=2^4$ and $4G=\{0,4\delta\}$ | $\Delta_1g_2$ and $ph_6$ permanent; $4\delta\ne0$, from computed tables over $\mathbb C$ (ours) |
| 102 | $\mathbb Z/4\oplus(\mathbb Z/2)^7$ | an element of filtration 13 has order 2, by its product with $\nu$; all doubles are multiples of $2\sigma\beta$ | $\Delta_1g_2$ permanent; what happens to $x_{103,7}$ (ours) |

*A tool:* a finite abelian $p$-group is known from the orders of its multiples $p^jG$ (`GroupInvariants.lean`). *The odd parts* are hypotheses, as they stand in Ravenel (`HasOddPart`); Lean adds that the stem is the sum of the two parts. That the stem is finite is no hypothesis: the sum needs only that every element has finite order, which is a theorem (Serre; `addOrderOf_stableStem_ne_zero`).

## 19. The rows for the top cell of $S/2$

`TopCell.lean` has a second general reader. The one of §11 needs a named row for every class under $S\to S/2$. This one uses the other end, $S/2\to S^1$: *what comes from there is killed by 2*. The tables often say that a class comes from there without naming the source, and that is enough. If $m$ of $N$ classes are not known to come from there, then
$|2G|\le2^m$; one tower of doubles then gives the group. `TopCellTable.exists_model` gives a model for every table that can be arranged in chains.

| Stems | File | Added from print |
|---|---|---|
| 97 | `TopCellStems.lean` | nothing |
| 70, 82, 90, 91, 92 | `TopCellStems.lean` | one statement each, named at the lists |
| 68, 69, 73, 77, 80 | `TopCellStemsLow.lean` | named at the lists |
| 66, 72 | `TopCellStemsLow.lean`, with the reader of §11 | named at the lists |

**All stems whose group is found in §11** have their odd part now too (`WholeStemsLow.lean`: 65 stems), and so have 47, 63, 66, 67, 69, 72, 73, 77, 80 and 85 (`WholeStemsTo85.lean`). A test compares each conclusion with the statement of the atlas.

## 20. The image of $J$ as a direct summand

In the stems $8k-1$ and $8k+3$ the image of $J$ is a second tower, so neither reader applies. `JSummand.lean` takes the $e$-invariant as a hypothesis: a homomorphism to a cyclic group of the right order, not zero on the element of the highest filtration. Lean proves that it is then injective on the image of $J$ and that this splits off.

- **47, 51, 63, 67, 79, 83, 87** (`JStems.lean`): the group. **95**: $K\oplus\mathbb Z/64$ with $|K|=2^{10}$; four permanent cycles are ours. For $K$ there is a list of four groups (§21).
- **23** (`TwoPrimary23.lean`): a class outside the image of $J$ lies in its lowest filtration, and is twice another by a hidden extension; the group needs an argument of its own.
- **45** (`TwoPrimary45.lean`): the group that the rows leave open (§11) is decided by one printed fact, a hidden extension by 4 on $\theta_{4.5}$.
- **71** (`TwoPrimary71.lean`): outside the image of $J$ there are two towers. A printed bracket argument for an element on $h_6c_0$ shows that they are independent.

## 21. Stems that stay open between two groups

Here the theorem says "one of these two groups", and there is a reason to doubt that the rows can decide.

| Stem | At 2 | What would decide |
|---|---|---|
| 74 | $(\mathbb Z/4)^3\oplus\mathbb Z/2$ or $\mathbb Z/8\oplus\mathbb Z/4\oplus(\mathbb Z/2)^2$ | whether four times a certain element is zero |
| 78 | $(\mathbb Z/4)^2\oplus(\mathbb Z/2)^3$ or $\mathbb Z/8\oplus(\mathbb Z/2)^4$ | the same |
| 81 | $\mathbb Z/8\oplus\mathbb Z/4\oplus(\mathbb Z/2)^5$ or $\mathbb Z/16\oplus(\mathbb Z/2)^6$ | whether eight times a certain element is zero |
| 98 | $(\mathbb Z/2)^6$ or $(\mathbb Z/2)^4\oplus\mathbb Z/4$ | whether twice the element on $h_2x_{95,7}$ is zero |
| 101, by the rows alone | $(\mathbb Z/2)^7$ or $(\mathbb Z/2)^5\oplus\mathbb Z/4$ | whether something on $h_2x_{98,14}$ is divisible by 2; more hypotheses say no, see below |

- **74, 78, 81.** The table of Isaksen, Wang and Xu states the first group. We know no argument in print that excludes the second. That they list no further hidden extension is not enough: after their Definition 2.10 they say that hidden extensions do not determine the multiplication by 2, with an element of the stem 45 as the example.
- **98.** The open differential, on $M_1h_2$, has two possible targets, and the theorem holds for both. That it is not zero is ours, from print and tables over $\mathbb C$. The element on $h_2x_{95,7}$ is not a product of $\nu$ with an element on $x_{95,7}$, because that class supports a $d_2$; so the doubles in the stem 95 say nothing here.
- **101.** One permanent cycle, $x_{101,7}$, is ours. *With more hypotheses* (`TwoPrimary101Whole.lean`) the group at 2 is $(\mathbb Z/2)^7$, and `stableStem_101` adds $(\mathbb Z/3)^2$ after Nakamura; since 2026-12-27 this is the statement of the atlas entry `classical_stable_pi_101`.
  In $S/2$ two open differentials, a $d_7$ and a $d_8$, could hit the image of $h_2x_{98,14}$. Lean proves both zero by a comparison with a complex $W$ of five cells. One fact about $W$ is ours and unrefereed (`proofs/stems-push.md` §23): a $d_3$ on (102,12), open in the table, is zero. That the $d_7$ on $h_3x_{95,7}$ is zero was ours too. The reader of the cards found a short reason: in $W$ the class is the product of $f_1$ in the stem 40 with the class in (62,4), and both are permanent cycles in the table.
  There is a model, in which $S/2$ and $W$ have no differentials; so it tests that the hypotheses agree with each other and not the comparison itself. The group with $\mathbb Z/4$ does not satisfy them.
- *Models.* For 98 and 101 there is a model with each of the two groups, so the hypotheses really do not decide. For 74, 78 and 81 there is a model with the first group only.
- *What we tried for 74, 78 and 81.* The method of the stem 85 below needs a map that sees the critical double. For 74 this double is hit in tmf. For 78 the tables of LWX for the cone on $2$ and $\eta$ leave the deciding row open. For 81 neither $\eta$ nor $\nu$ sees the element in filtration 12. In 78 and 81 the double is a multiple of $\tau$ in the weight concerned, so the cofibre of $\tau$ does not see it.

**The stem 104** (`TwoPrimary104.lean`). At 2 it is $(\mathbb Z/2)^n\oplus(\mathbb Z/4)^j$ with $n+2j=6$ and $j\le1$, or $n+2j=7$ and $j\le2$: five groups. All hypotheses are rows of the table; no argument of ours is used.

- One differential is open, on (104,9). It can only be a $d_6$ onto $e_0g\,x_{66,7}$ in (103,15), and it decides between the two orders. By §25 it also decides the order of the stem 103.
- Five of the classes that are left, in the filtrations 6, 13, 16, 17 and 51, come from the top cell of $S/2$ and so detect elements of order 2.
- The class in (104,10) detects no double, because its image in $S/2$ is not hit. So all doubles lie above filtration 10, where 2 kills everything, and $4\pi=0$.
- There is a model with each of the five groups. A summand $\mathbb Z/4$ needs one of the two open lines of $S/2$ in the stem 105, on (105,7) and (105,9), to support a differential that is not zero, and two summands need both (a count of the reader of the cards, not in Lean).

**The stem 123** (`TwoPrimary123.lean`). At 2 it is $K\oplus\mathbb Z/8$ with $K=(\mathbb Z/2)^2$, $(\mathbb Z/2)^3$ or $\mathbb Z/2\oplus\mathbb Z/4$. The $\mathbb Z/8$ is the image of $J$. The hypotheses are rows of the table and the $e$-invariant.

- One differential is open, on (123,9). It can only be a $d_{12}$ onto (122,21); if it is not zero, $K=(\mathbb Z/2)^2$.
- Otherwise the question is whether twice an element on (123,9) is zero. The classes in the filtrations 17 and 18 come from the top cell of $S/2$ and detect elements of order 2.
- There is a model with each of the three groups.

**The stem 124** (`TwoPrimary124.lean`). At 2 it is $(\mathbb Z/2)^n\oplus(\mathbb Z/4)^j$ with $(n+2j,j)$ one of $(5,0)$, $(5,1)$, $(6,1)$, $(6,2)$, $(7,2)$. All hypotheses are rows of the table.

- No differential out of the stem is open, but two into it are, on (125,9) and (125,11). Each can hit the class in filtration 16, 19 or 23: 13 cases, and the theorem holds in all of them.
- All classes but those in the filtrations 14 and 15 come from the top cell of $S/2$. Twice an element of filtration 14 or more has filtration 16 or more, where 2 kills everything. So $4\pi=0$.
- If the class in (124,16) is not hit, it detects a double, and so does the class in (124,19). So there are two summands $\mathbb Z/4$ if neither differential hits anything, and at least one if only one of them does.
- The row for (124,19) does not name its source. The first reader of the cards found it; before, the list had seven groups. The second reader found that it also follows from $S/2$, where the image of the class is hit.
- There is a model with each of the five groups.
- *With one more hypothesis* (`twoPrimary_stableStem_124_three`) three groups are left, $(\mathbb Z/2)^4\oplus\mathbb Z/4$, $(\mathbb Z/2)^2\oplus(\mathbb Z/4)^2$ and $(\mathbb Z/2)^3\oplus(\mathbb Z/4)^2$, with a model of each: the open class in (125,9), $h_5x_{94,8}$, hits nothing in the stem. This is an argument of ours (`proofs/stems-push.md` §22, step 4): $d_3(x_{126,6})$ is this class, up to one that is permanent.

**The stem 85** (`stableStem_85` in `WholeStemsTo85.lean`): $(\mathbb Z/2)^5\oplus(\mathbb Z/4)^2$ at 2, and the statement of the atlas entry. Writing it down found a gap: the entry gives the two doubles, $x$ in filtration $5\to7$ and $y$ in $13\to14$, and did not say why $4x=0$ (it does now). If $4x=2y$, the group is $(\mathbb Z/2)^6\oplus\mathbb Z/8$. A reader of the cards found an argument that closes it:

1. $\pi_{85,44}$ over $\mathbb C$ is the whole 2-primary stem, and it maps to $\pi_{85,44}(C\tau)=\mathrm{Ext}^{3,88}$, the edge map of the Adams–Novikov spectral sequence. For the multiplication by $\tau$ out of the weight 44 has its kernel in a quotient of $\mathrm{Ext}^{0,86}=0$ and its cokernel in $\mathrm{Ext}^{1,86}=\mathbb Z/2$, whose class $\alpha_{43}$ supports a $d_3$.
2. That group is $(\mathbb Z/2)^4\oplus\mathbb Z/4$ by our computation, and the published machine data of Isaksen, Wang and Xu agree, so all multiples of 4 go to zero. But $2y$ lies on $\Delta^2h_0x$, which is left in the cofibre of $\tau$.
3. So $2y$ is no multiple of 4. This step and the count are in Lean; 1 and 2 are hypotheses.

The double of $x$ is still a conclusion of ours that nobody outside has checked, and the order $2^9$ rests on a $d_9$ from the machine table.

**The stem 95** (`TwoPrimary95.lean`). The atlas has a short list of four groups (`proofs/stems-push.md` §21), and Lean proves it from the hypotheses. Beside the image of $J$ there is a group $K$ of order $2^{10}$. Its elements of filtration at least 11 form a subgroup $V$ killed by 2.
Modulo $V$, four elements generate $K$: $a$ on $d_1h_6$ with $2a=0$, $c$ on $h_2g_3$, $D$ on $\Delta h_1h_3h_6$ and $\beta$ on $h_1x_{94,8}$. So $2K$ is generated by $2c\notin V$ and by $4c$, $2D$ and $2\beta$ in $V$, and the orders of $2K$ and $4K$ give the group:

| $4c$ | $\lvert2K\rvert$ | $K$ |
|---|---|---|
| 0 | 4 | $(\mathbb Z/4)^2\oplus(\mathbb Z/2)^6$ |
| 0 | 8 | $(\mathbb Z/4)^3\oplus(\mathbb Z/2)^4$ |
| not 0 | 8 | $\mathbb Z/8\oplus\mathbb Z/4\oplus(\mathbb Z/2)^5$ |
| not 0 | 16 | $\mathbb Z/8\oplus(\mathbb Z/4)^2\oplus(\mathbb Z/2)^3$ |

A fifth group needs $4c=2\beta$. This is excluded, because $\sigma\cdot2\beta\neq0$ and $4\sigma c=0$ in the stem 102. What would decide between the four is whether $4c$ is zero, and whether $2D$ is a sum of $4c$ and $2\beta$. There is a model with each of the four groups, so the hypotheses do not decide.

## 22. Models and wrong inputs

Every theorem of §17 to §21 has a model of its hypotheses at 2, so none is true for the empty reason. A model is a sum of cyclic groups with a filtration, never the Adams spectral sequence. In several models other stems have only the classes that the argument names.

For the stems with hypotheses of their own we left out one hypothesis at a time and looked whether the proof still compiles. This, and rereading, found hypotheses that a proof did not need (74, 85); they were removed. It was not done for the generated lists one by one, only for their general theorems. A field of the stem 45 (`w_mem`) is used only for the model. As in §13, this shows what our proof uses, not what is needed.

## 23. The reading of the new cards

Since 2026-12-27 fresh agents have read all cards, 259, of which 233 are confirmed, 26 confirmed in part and none refuted. Each had the sources and the raw tables. The readers of the stems on which the argument is ours had our notes of the push as well, since those are the source. What is left of the cards that are confirmed in part is in their notes. What the readings changed or left open:

- **85:** the missing step $4x=0$, with its argument, from one reader; a second one, who had not seen that report, confirmed it and gave the shorter reason in step 1 of §21.
- **78:** one line of the table for this stem is from print (IWX Lemma 5.16), not from LWX; with the table alone the order would be $2^8$.
- **74, 78, 81:** that print states a group is no argument that the hypotheses exclude the other.
- **71, 79:** Ravenel's Theorem 3.4.16 (b) describes the image of $J$ as printed for odd $i$ only. These two stems use it for even $i$, which is our reading.
- **The weakest inputs.** 98: that $M_1h_2$ supports a differential. 102, 96 and 95: that $\Delta_1g_2$ is permanent, which uses a machine row that we could not prove. 93: IWX Lemma 5.65 has a sentence without proof. 86: the element of order 2 rests on IWX Lemma 5.78 and an argument of ours. 85: the double of $x$. 97: only the machine table.

The readers are language models of the same kind as the author. This is no independent expert.

## 24. All stems at a glance

99 stems have a theorem on the whole group, `stableStem_‹n›`, whose conclusion is the statement of the atlas. The other nine have one at 2 only, `twoPrimary_stableStem_‹n›`. A test compares this table with the Lean files.

| Stems | What the theorem gives | File |
|---|---|---|
| 1 to 62 without 23, 45, 47, 51; 64, 65, 75, 76, 84, 88, 89 | the whole group | `WholeStemsLow.lean` |
| 23, 45, 71 | the whole group | `TwoPrimary23.lean`, `TwoPrimary45.lean`, `TwoPrimary71.lean` |
| 51, 79, 83, 87 | the whole group | `JStems.lean` |
| 47, 63, 66, 67, 69, 72, 73, 77, 80, 85 | the whole group | `WholeStemsTo85.lean` |
| 68 | the whole group | `TopCellStemsLow.lean` |
| 70, 82, 90, 91, 92, 97 | the whole group | `TopCellStems.lean` |
| 86, 93, 94, 96, 102 | the whole group | `WholeStems.lean` |
| 105, 108, 109, 110 | the whole group | `TwoPrimary105.lean`, `TwoPrimary108.lean`, `TwoPrimary109.lean`, `Stem110.lean` |
| 101 | the whole group | `TwoPrimary101Whole.lean`; with fewer hypotheses one of two groups at 2 in `TwoPrimary101.lean` |
| 74, 78, 81, 98 | at 2, one of two groups | `TwoPrimaryTwoTowers.lean`, `TwoPrimary98.lean` |
| 95 | at 2, $\mathbb Z/64$ and one of four groups of order $2^{10}$ | `TwoPrimary95.lean`; the order alone, with fewer hypotheses, in `JStems.lean` |
| 104 | at 2, one of five groups | `TwoPrimary104.lean` |
| 106 | at 2, one of three groups | `TwoPrimary106.lean` |
| 123 | at 2, one of three groups | `TwoPrimary123.lean` |
| 124 | at 2, one of five groups; with one hypothesis of ours, one of three | `TwoPrimary124.lean` |
| 99, 100, 103, 107, 111 to 122, from 125 on | nothing on the group at 2; to 127 bounds for the order (§25); at 3 the stems to 158 (§15) | – |

## 25. Bounds for the orders to stem 127

`TwoPrimaryOrders.lean` has a theorem on the order alone, for every stem from 91 to 124. The hypothesis is four counts for each stem to 125, read off the table of LWX: the stem, the number $N$ of its lines, the number $a$ of lines with a known differential, the number $o$ of open lines. No argument of ours is used.

*The deduction.* A differential out of the stem $n+1$ is one into the stem $n$. So $N-(a+o)-(a'+o')\le k\le N-a-a'$ for the order $2^k$, with $a'$, $o'$ for the stem $n+1$. In 93, 97 and 110 nothing is open, and the order is exact.

*A second theorem* has 16 of the open lines settled, and narrower ranges. One follows from the table: a class in (101,34) is hit by a $d_4$ whose source the table does not name, and only (102,30) can be it. Two rest on other published sources: $d_5(g_3)$ in the stem 92 and $d_5(D_{11})$ in 109. Thirteen are conclusions of ours: nine permanent cycles in the stems 95, 96, 101, 103, 106 and 120, and differentials in 99, 108, 113 and 121.

*A third theorem* also bounds how many of the open lines can support a differential, because each needs a target of its own in the stem below. In the stem 100, for example, the open classes of filtration 8 and 9 both need a target of filtration at least 18, and beside the image of $J$ only (99,18) is there; so three of the four differentials at most are not zero.

*A fourth theorem* (`twoPrimary_stem_order_bounds_narrow`) has the five differentials of `proofs/stems-push.md` §22 as well, and goes on to the stem 127. All five are arguments of ours. The lower ends in 126 and 127 also need the weights over $\mathbb C$ from our own program, with our own table for the cofibre of $\tau$ (`proofs/stems-push.md` §18 and §22); this is the weakest input. Its hypotheses imply those of the third theorem (`OrderInputs.of_narrow`); the first three do not need them and stay as they are.

*Linked orders.* If only the stem $n+1$ has open lines, the same number of differentials enters the orders of $n$ and of $n+1$, and each gives the other. `twoPrimary_stem_orders_linked`: with $2^{k_n}$ for the order, $k_{99}=k_{100}+3$, $k_{103}=k_{104}+2$, $k_{106}=k_{107}-3$ and $k_{111}=k_{112}+7$, under the hypothesis of the second theorem.

The stems without a theorem on the group, and 104, 123 and 124, with the range of $k$:

| Stem | Table only | 16 lines settled | with caps | with five differentials |
|---|---|---|---|---|
| 99 | 8 to 13 | 8 to 12 | 9 to 12 | 9 to 12 |
| 100 | 4 to 9 | 5 to 9 | 6 to 9 | 6 to 9 |
| 103 | 6 to 9 | 8 to 9 | 8 to 9 | 8 to 9 |
| 104 | 6 to 7 | 6 to 7 | 6 to 7 | 6 to 7 |
| 107 | 6 to 10 | 6 to 9 | 7 to 9 | 7 to 9 |
| 111 | 13 to 16 | 13 to 16 | 14 to 16 | 14 to 16 |
| 112 | 6 to 10 | 6 to 9 | 7 to 9 | 7 to 9 |
| 113 | 7 to 11 | 7 to 10 | 7 to 10 | 7 to 8 |
| 114 | 6 to 11 | 6 to 11 | 6 to 11 | 6 to 8 |
| 115 | 12 to 14 | 12 to 14 | 12 to 14 | 12 to 13 |
| 116 | 7 to 9 | 7 to 9 | 8 to 9 | 8 to 9 |
| 117 | 4 to 10 | 4 to 10 | 5 to 10 | 5 to 10 |
| 118 | 5 to 13 | 5 to 13 | 5 to 13 | 5 to 13 |
| 119 | 7 to 14 | 8 to 14 | 8 to 14 | 8 to 14 |
| 120 | 0 to 8 | 0 to 7 | 4 to 7 | 4 to 7 |
| 121 | 3 to 10 | 3 to 9 | 7 to 9 | 7 to 9 |
| 122 | 5 to 7 | 5 to 7 | 5 to 7 | 5 to 7 |
| 123 | 5 to 6 | 5 to 6 | 5 to 6 | 5 to 6 |
| 124 | 5 to 7 | 5 to 7 | 5 to 7 | 6 to 7 |
| 125 | – | – | – | 2 to 4 |
| 126 | – | – | – | 5 to 8 |
| 127 | – | – | – | 18 to 24 |

- The last column is the range of the atlas (`data/ext/stem-ranges-lwx-2.json`) in all stems from 91 to 127. The third one differs from it only in 113, 114, 115 and 124, by the five differentials. In 100, 107, 117 and 121 the lower ends 6, 7, 5 and 7 were found here first; the sharper count of `proofs/stem-bounds.md` §6, made without knowledge of this one, gives the same.
- In the stems 91 to 98, 101, 102, 105 and 108 to 110 the second theorem gives the order exactly.
- From 125 on most lower ends of the first list are empty, so the first three lists stop there.
- The models have all open lines permanent, so their orders are the upper ends.

## 26. A first test on unstable groups

`UnstableStems.lean` derives six groups of Toda's table at 2 from the EHP sequence of James. They are known; the test is of the method.

| Group | At 2 | What decides it |
|---|---|---|
| $\pi_6(S^3)$ | $\mathbb Z/4$ | the count, and $2\nu'=\eta_3^3\neq0$ |
| $\pi_8(S^5)$ | $\mathbb Z/8$ | $[\iota_4,\iota_4]=\pm(2\nu_4-E\nu')$ generates the kernel of $E$ |
| $\pi_7(S^3)$ | $\mathbb Z/2$ | the count |
| $\pi_8(S^4)$ | $(\mathbb Z/2)^2$ | the splitting by the Hopf map, which is a theorem in Lean |
| $\pi_9(S^5)$ | $\mathbb Z/2$ | the count, with $P(\eta_9)\neq0$ |
| $\pi_{10}(S^6)$ | 0 | $[\iota_5,\iota_5]\neq0$ generates the kernel of $E$ |

- **More is real here than in the stable theorems.** The groups and the suspension are those of the spheres. $\pi_{n+1}(S^n)$ and $\pi_{n+2}(S^n)$, Freudenthal's theorem, the splittings of $S^2$ and $S^4$, a Hopf class $\nu\in\pi_7(S^4)$ that generates a complement of the suspensions, and that $\pi_6(S^3)$ is torsion (Serre) are theorems, collected in `known_spheres`. $H$ and $P$ do not exist in Lean, so the pieces of the sequence are hypotheses.
- **The count** (`EHPAt.card`) is one line: $|\pi_{i+1}(S^{n+1})|\cdot|\operatorname{im}P|=|\pi_i(S^n)|\cdot|\operatorname{im}H|$. It gives orders; for groups each place needs its own input.
- **A trap.** Taking 2-primary parts is not exact on sequences with an infinite group. The sequence cannot be assumed everywhere in this form: before $\pi_{10}(S^6)$ comes $\pi_{11}(S^{11})=\mathbb Z$, with 2-primary part 0, and the group would come out as $\mathbb Z/2$. At two places the hypothesis is therefore about whole groups: the kernel of $E$ for $n=4$ (`Edge`), and the sequence itself for $n=5$ (`EdgeSequence`), which James has on the whole groups for $n$ odd.
- **$[\iota_5,\iota_5]\neq0$ from the Hopf invariant.** Toda reads it off from $\pi_{10}(S^6)=0$, which would be a circle here. James (1957, pp. 97–98) has another way: $P$ takes a generator of $\pi_{11}(S^{11})$ to the square, its kernel is the image of $H$ on $\pi_{11}(S^6)$, and this image is the even numbers, as there is no map $S^{11}\to S^6$ of Hopf invariant one (Adem; 6 is not a power of 2). So the square is not zero, has order 2, and $\pi_{10}(S^6)=0$ at 2 is a conclusion.
- There is a model of all hypotheses, with the groups of the table.

**What was removed on 2026-12-28.**

| Hypothesis | Why it is not needed |
|---|---|
| $P=0$ on $\pi_7(S^5)$, $H$ onto $\pi_6(S^5)$, $2x\neq0$ if $H(x)\neq0$ | $\pi_6(S^3)$ has an element of order 4; then the count leaves one possibility |
| $H$ onto $\pi_7(S^5)$ | if not, the counts would leave nothing of $\pi_9(S^5)$ at 2, but $[\iota_5,\iota_5]\neq0$ is there. So $\pi_7(S^3)$ rests on the Hopf invariant too |
| $\nu$ generates a complement of the suspensions in $\pi_7(S^4)$ (two hypotheses) | a theorem, from `HopfSplitting.bijective_coprod` |
| $\pi_6(S^3)$ and $\pi_9(S^5)$ are finite | the first is torsion, by our proof of Serre's theorem, and that is enough; the second is not used |
| $[\iota_5,\iota_5]$ is not zero, has order 2 and generates the kernel of $E$ | the sequence for $n=5$ and the Hopf invariants on $\pi_{11}(S^6)$, both assumed now |
| every whole stem is finite (`HasOddPart`, `OnlyTwoAndThree`; not only here) | the stems of positive degree are torsion, by the same theorem |

**What stays, and why.**

| Hypothesis | Why |
|---|---|
| the pieces of the sequence | $H$ and $P$ would have to be built in Lean |
| $P$ onto $\pi_6(S^2)$ (`P₄₂`) | the count allows other orders of $\pi_7(S^3)$; the reason is a composition, $P(\nu_5)=\pm\eta_2\nu'$ |
| $P$ injective on $\pi_{10}(S^9)$ (`P₄₄`) | equivalent to the order 2 of $\pi_9(S^5)$ at 2, given the rest; the reason is a composition too |
| the order of $\nu'$ (`order_ν'`) | it decides $\mathbb Z/4$ against $(\mathbb Z/2)^2$ |
| $[\iota_4,\iota_4]=\pm(2\nu_4-E\nu')$ (`edge₄`) | it decides $\pi_8(S^5)$; Whitehead products do not exist in our Lean files |
| the Hopf invariants on $\pi_{11}(S^6)$ (`even₆`) | needs Steenrod squares on the cohomology of spaces |

**The other cards.** We went through the claims and the fields of all of them for the same question. Besides finiteness one is a conclusion of another conditional theorem: that 4 kills the 2-primary stem 102 (`exponent-102`, used for the stem 95). It stays, since the hypotheses of `twoPrimary_stableStem_102` in its place would be more. The rows of the tables, the products and the lifts are data for one place each; none was found to follow from the others. This was a reading, not a proof that none does.

**What it says about the stems 33 to 50.** The count carries over as it stands. The work is in the input: for each place the images of $P$ and $H$, which come from Baer's data and arguments of ours. For a table of hundreds of places they would have to be written by a program, as in §11, with the open places named. Not built.

## 27. One rule for extensions

`KilledClasses.lean` and `ThreePrimaryExtensions.lean`. A class on the page 2 that detects an element killed by $p$ comes from a map of spectra that raises the filtration and whose image $p$ kills: the boundary map of a cofibre sequence, by the geometric boundary theorem (Ravenel, Theorem 2.3.4, p. 54, read in the online edition on 2026-12-29), or the product with a class of order $p$. In Lean this is a `KilledMap`, a `ShiftMap` with the property that $p$ kills its image. From it, at any prime:

- such a class that is not hit gives an element of order dividing $p$ in exactly its filtration (`exists_killed`);
- two independent ones give two elements independent modulo the higher filtration (`exists_killed_pair`);
- if every permanent cycle of a filtration is such a class, there is no hidden extension by $p$ from it (`stage_le_sup_killedBy`).

**At 3.** `Lift110` follows from the boundary $S/3\to S^1$, a permanent cycle in the stem 111 and that its image is not zero. `Lifts109` follows from the product with $\alpha_1$, the two boundaries from $S/(3,v_1^2)$, two permanent cycles and that the images are independent. Both conditional theorems are restated in that form (`threePrimary_stableStem_110_of_boundary`, `…_109_of_boundary`). For the stems 109 to 158 `extensions_of_killedClasses` reduces `Extensions.lifts` to a statement on the page 2.

**What is assumed now.** `ShiftMap.detects` for each map, that 3 kills its image, a permanent cycle of its source and that its image is not zero (or independent). The old statements about elements of the homotopy group are deduced.

**What it does not do.** The sources of the maps are spectral sequences about which nothing else is assumed: that they are those of $S/3$, of $S$ and of $S/(3,v_1^2)$, and that the classes are the ones of Belmont–Shimomura and of Ravenel's table, is said in the comments and not in the statements. The geometric boundary theorem is not proved. For the 15 stems of the range with an input on extensions no instance with named classes is written, since the classes of its page 2 are not in Lean. A new input on extensions still needs a second reader for the class.

**Model.** In the stems 110 and 109 one spectral sequence has `PageInputs`, converges in TauCeti's sense and has the maps with their classes (`exists_killedMap_110`, `exists_killedMaps_109`); the maps are made up.

## 28. Unstable groups, many at once

`UnstableCells.lean`, `UnstableCertificate.lean` and the generated `UnstableCells{Data,DataModel,Orders}.lean` (`scripts/conditional_unstable.py`, from the last pages in `tests/fixtures/unstable_propagation.json`). At 2, stems 33 to 50. No entry of the atlas changes its status by this.

**Design.** A *cell* is a group with the last page of its unstable Adams spectral sequence: the dimensions of the layers and $h_0$ (`Page`). A class is *killed by* $2^k$ if it has a representative $x$ with $2^kx=0$. Three theorems give such classes:

1. *degrees:* $h_0^kc=0$ and every layer of filtration $\ge f+k+1$ is $h_0^k$ of one above $f$;
2. *maps:* a homomorphism ($E$, $H$, $P$, composition) takes them to such classes, whatever it does elsewhere;
3. *a known group*, if it has as many elements killed by $2^k$ as the page allows.

A fourth theorem reads off the group: if chains $c,h_0c,\dots,h_0^{k-1}c$ form a basis of the layers and each $c$ is killed by $2^k$, the group is $\bigoplus\mathbb Z/2^k$. What the three do not give is an assumed statement. A certificate lists the steps; a program in Lean checks it, and is proved right once.

**What comes out.**

| | cells |
|---|---|
| order from the page alone, as in the atlas | 552 |
| group, the atlas's (`sphere_groups`) | 414 |
| of these with no assumed statement | 109 |

The data have 569 cells, 999 maps, 90 known groups of the stems $\le32$ and 454 assumed statements. Where the atlas has a group and the last page is known, $h_0$ on the page gives the group of the atlas in 414 cells; in 100 it gives another one, so there is a hidden extension, and those cells are not treated. In no cell does the atlas have an order that is not the size of the page.

**What is assumed, and how strong it is.** The pages are ours (§§21 to 23 of the unstable proofs) with stable differentials of Lin, Wang and Xu; that they are the last pages is part of the hypothesis. That no differential longer than $d_8$ occurs is not shown for every cell: the orders of $(10,46)$, $(18,48)$, $(28,49)$, $(28,50)$, $(32,50)$ and $(33,50)$ (sphere, stem) are given in the atlas only on that condition. None of the 414 groups is among the flagged cells. A fresh reader (a language model) tried to refute the four hypotheses and refuted none; it did not rerun the programs or read the hand arguments behind the assumed statements. The maps are matrices from the same programs. A theorem with no assumed statement is as strong as these; one with an assumed statement says only that the group follows once the listed extensions are excluded, which is most of the difficulty in these cells.

**Model.** The split groups, without hidden extensions, carry all pages, maps and known groups at once (`exists_model`, checked in the kernel). It shows that the hypotheses do not contradict each other, and nothing about spheres.

**Not done.** Hidden extensions in the chains (the 100 cells); the pages from the rows of the $E_2$ page and the differentials (`Rows.lean` does this for any spectral sequence, but the data have only the last page, and producing the others is a run of about 25 minutes); deriving more of the 454 statements (the propagation of `proofs/unstable-groups.md` §10 has further rules: counting, splittings, exact sequences).

