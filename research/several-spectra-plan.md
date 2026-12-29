# A general engine for several spectra

> 2026-12-24, begun the same day: Konrad wanted to go on with it, so the condition of §2 no longer holds it back. **Stages 0 to 3 are done** (§7 to §10). **The engine is the reference** since 2026-12-25 (Konrad), and the old ledger is a test of it (§9). The state of the other stages is in §4.
> Option 1, the ledger extended, is in `stems-procedure.md` and `proofs/tau-extensions.md`; it was the reference until then.
> LWX below is arXiv 2412.10879v2, and "the machine paper" is its companion arXiv 2412.10876v2 (Lin, Wang, Xu, *Machine proofs for Adams differentials and extension problems among CW spectra*).

## 1. What it would be for

The ledger knows one spectrum, the sphere, and uses $C\tau$ and the cofibres of 2, η, ν as sources of fixed tables. Every new spectrum needs a rule of its own (M, F). A general engine treats all spectra alike: each has a spectral sequence, each map carries facts.
What only it can give:

- the **Generalized Leibniz Rule** and the **Generalized Mahowald Trick** of LWX (Theorems 6.1 and 6.12) in full, with their test for crossings;
- differentials *in* the small complexes from the sphere, and back again, until nothing new comes. Today the complexes give and never receive;
- brackets as compositions through a cofibre, the basis for shuffles;
- mmf or tmf as one more spectrum, not a rule.

What it would *not* give: the choice of the bracket, the choice of the complex, new geometric input (`stems-procedure.md` §6).

## 2. When to begin

Not before the cheap gains are used up: rows 3 and 4 of `stems-procedure.md` §7, and extensions as facts that rule E reads (`proofs/tau-extensions.md` §7). Begin when one of these holds:

- most of what stays open to stem 112 needs a differential in a complex that itself depends on the sphere; or
- there is a stem from 94 on where one named complex would settle the open factor 2; or
- LWX's own data and proofs turn out not to cover what the atlas wants to say. If they do cover it, reading their proofs is cheaper than a second machine.

## 3. The design

**Objects.** A *spectrum* has a name, tables of Ext as a module over Ext of the sphere, and a range in which they are complete. A *map* has source, target, shift of degrees and a matrix on Ext, with a sign for "unknown". A *triangle* is three maps. A *pairing* is a bilinear
map, such as $M\wedge DM\to S$.

**Facts**, in the format of `proof_trace.py`, which carries over: number, rule, premises, replay. New is that a fact names its spectrum, and that its class is a vector and not a basis element.

| Fact | Content |
|---|---|
| `differential` | $d_r(x)=y$ modulo a stated space |
| `zero_through` | $d_2,\dots,d_r$ vanish on $x$ |
| `extension` | along a map $f$: $x$ goes to $y$, for some or for every element |
| `no_crossing` | for a differential or an extension, in a stated range of filtrations |

Vectors matter: the trap of `proofs/tau-extensions.md` §4 (a sum lives longer than its summands) and the 8 permanent cycles that are known only up to a sum both come from verdicts on basis elements.

**Rules**, few and general: naturality, linearity, Leibniz for a pairing, exactness of a triangle, the two theorems of LWX. The special rules of today should come out as cases, and that is the first test: B, T from naturality for $C\tau$; M from the triangle of 2, η, ν; F from the pairing.

**Synthetic or not.** To work over $\mathbb C$ with $C\tau$ as one of the spectra fits our tables. A purely classical engine would be smaller but would lose the best source of differentials that we have.

## 4. Stages

Each ends with a test, and the work can stop there with something useful.

| | Stage | Test | Needs |
|---|---|---|---|
| 0 | *Done, §7:* read arXiv 2412.10876; compare its format and its proofs with ours | a page in this note: what they have, what we would add | reading only |
| 1 | *Done, §8:* verdicts on vectors, in the present ledger | same results as today, and the 8 sums become facts (5 did, 3 are open) | existing tables |
| 2 | *Done, §9:* the engine for $S$, $C\tau$ and the cofibres of 2, η, ν | gives at least everything of the ledger to stem 90, no contradiction, blind against print (passed) | existing tables |
| 3 | *Done, §10:* the Leibniz rule and the Mahowald trick with crossings | LWX Example 6.8 (false without the condition) is refused; blind gain counted (passed) | existing tables |
| 4 | *Begun, §12: $C\sigma$ settles one class to stem 90, left out for now.* More complexes: two and three cells from 2, η, ν, σ | gain per complex to stem 90; keep only those that give something | **new Ext runs, to be asked for** |
| 5 | *Done, `stems-procedure.md` §14, but for differentials that only mmf has:* mmf over ℂ, with tmf as a table | IWX Tables 4 to 8, rows with the reason tmf or mmf: 73 of 74 | $\mathrm{mmf}/\tau$, that is the algebraic Novikov spectral sequence of tmf |
| 6 | Brackets from a fixed list of entries, with indeterminacy | the 7 missed differentials whose reason is a shuffle | stage 3 |

Stages 0 and 1 are worth doing by themselves. Stage 2 is the point of decision: if the new engine is not clearly simpler than the ledger with its rules, stop there.

## 5. What can go wrong

- **Size.** The ledger has 47,000 facts for one spectrum. With maps in both directions the number of facts and of repeated passes grows with every complex. Measure in stage 2 before anything is added; Python may not do.
- **Crossings** are statements that something does *not* happen, so they need complete knowledge of whole degrees, and "unknown" is the normal case beyond stem 60. In the exactness rule an open class already spoils most of the counts there.
- **Two engines.** While both exist, their results must be compared, not merged. The ledger was the reference until stage 2 had passed; now it is a test of the engine.
- **Trust.** Our rules M, F, H, E, K and those for extensions are unrefereed. A general engine should rest on published theorems where they exist, and the plan should not start with the hope that more code replaces a reader.

## 6. To be asked of Konrad when it starts

1. The runs of stage 4: which complexes, how far, on which machine. $C\sigma$ is done and left out for now, §12. Open: whether complexes with three and more cells are worth a program.
2. Whether to write to anyone about the machine of LWX instead of building a second one.

## 7. Stage 0: the machine paper, and what we would add

*Read 2026-12-24: all of arXiv 2412.10876v2 (30 pages; of the tables 18 to 29 only the form). Not read: the data set itself (Zenodo 14272279), its 21 million proof rows, and the code. The comparison is ours.*

**What they have.** All of it is at the prime 2 and classical.

- 49 spectra with their Ext (Table 1): the sphere and tmf to $t=261$, the others mostly to 200. Among them the cofibres of 2, η, ν, σ, θ₄, θ₅, complexes with 3 to 5 cells, smash products, stunted projective spaces. 180 maps (Tables 6 to 9),
  61 cofibre sequences (Tables 13, 14). All $d_2$ by the secondary Steenrod algebra in the range of Table 11, for the sphere to $t=176$ (§2.3).
- A second program, `./ss`, that treats all spectra alike. A differential and an extension along a map are the same kind of object: an isomorphism between subquotients, whose value is a coset ((3.1) to (3.4), §3). That is the design of our §3.
- *Rules* (§4, the list of reasons, pp. 18, 19): $d_2$; naturality; the Leibniz rule; degree reasons; $d_r(x^2)=0$ if $d_{r-1}(x)=0$; values that are the same for every candidate; relations such as ην = 0; the Generalized Leibniz Rule and
  the Generalized Mahowald Trick of LWX with the conditions the machine has checked.
- *The step we do not have* (Proof Structures 4.1 to 4.3): list all candidates for $d_r(x)$, assume each in turn, propagate, and keep the one that gives no contradiction. The assumptions can be nested.
- *Three differentials are put in by hand* (§3, p. 13): two from the image of J, one of tmf from power operations.

**The format of their proofs** (§4, Table 17). A row has a number, a depth, a reason, the spectrum or the map, the degree, $r$, $x$, $dx$ and a text. The depth is the nesting of the assumptions. A refuted assumption carries its derivation as text up to the contradiction. A
row does not list the numbers of the facts it uses; one searches for them by bidegree (Remark 4.4). So a proof can be read, but a small checker would have to parse the text and find the premises itself. We saw no statement about a second program that checks the rows.

**What they do not have.**

1. $C\tau$, weights, or anything over $\mathbb C$. The classes killed by a power of τ and their differentials are not visible there, and the rigid input that starts our ledger is not used.
2. Premises by number, and a replay from the premises alone.
3. The spectra are given up to a choice (Remark 2.6: a name stands for every spectrum with these cofibre sequences). That is no error, but explicit elements cannot be read off without more work.

**Do their data already cover what we want?** In part.

| We want | Covered by them? |
|---|---|
| Orders of the classical stems 91 to 127 | Yes, as far as anyone has them: their data leave 31 of these 37 stems with a range (`data/ext/stem-ranges-lwx-2.json`, ours from their data). We do not expect to do better there with a few small complexes. |
| Beyond stem 127 | No proof rows seen for it; their Ext of the sphere reaches $t=261$. |
| Stems over $\mathbb C$, τ-torsion, hidden τ extensions | No. |
| An independent confirmation of their differentials | No, by definition. Ours starts from $C\tau$, theirs from $d_2$, products and many complexes. |
| Explicit elements | No. |

**So is an engine of our own worth it?** Not as a second way to the classical orders to stem 127; for that, reading their rows is cheaper. It is worth it for the stems over $\mathbb C$, as an independent check, and for proofs with premises. That is enough to go on to
stage 2 and to measure there; it is no reason to rebuild their list of 49 spectra. Two things to take over: differentials and extensions as one kind of fact, and, later, assuming each candidate in turn.

## 8. Stage 1: verdicts on sums

*Built 2026-12-24: `scripts/stems/vector_verdicts.py`, `replay_vectors.py`, `vector_blind_test.py`; the old programs are unchanged. The arguments are ours and nobody has refereed them; everything here was only computed.*

**Which sums, and why they are enough.** Let $x_1,\dots,x_k$ in one degree support known $d_r$ with values $y_i$. If a sum of the $y_i$ lies in the space $L_r$ of what is proved to be hit by shorter differentials, then it is zero on $E_r$, and the sum $s$ of
these $x_i$ survives to $E_{r+1}$, as each $x_i$ survives to $E_r$ and $d_r$ is linear. One $s$ is taken for each independent relation, and again among sums that die later. The rules B, T, C, M, P, F and K are statements about classes of Ext, so they are applied to $s$
as they stand; rules E and H are not used for sums.

**Who reads them.** Rule P: a sum that is a permanent cycle is a factor and a summand like others. And the space of what *may* be hit: where two classes of the source degree died early, the old ledger gave up, as their sum may live longer. Now it asks for the
relations between their values (modulo everything that may be hit), and gives up only if such a sum is open.

| Classes and τ-multiples to stem 112 | ledger | with sums | without published classical data: ledger | with sums |
|---|---|---|---|---|
| open | 722 | **709** | 1165 | **1148** |
| verdicts or named differentials that changed | | 0 | | 0 |
| sums with a verdict of their own | – | 1620 | – | 1593 |
| of these permanent cycles | – | 1577 | – | 1537 |
| of these that support a differential | – | 9 | – | 4 |
| of these open | – | 34 | – | 52 |

- **The 8 sums.** The plan expected 8 facts. **Five** are now proved permanent: $\Delta^2h_0h_2g$, $\Delta^2h_0^2h_2g$, $\Delta^2h_2^2g$, $P^2h_1^3h_6$, $h_1h_6d_0$ (four without classical data). For the other three the ledger had only shown that the sum outlives
  its summands, and the blind test had counted that as survival: $\Delta^2h_2g$ at (71,13) has page 7 left, $\tau h_1W_1$ at (70,14) page 4, $\tau h_6g$ at (83,5) eight pages.
- **What the count of deaths was worth.** To stem 90 the ledger has 4,079 classes that die, but the rank of the differentials it has proved is only 3,661: the other 418 are sums that live on. A bound that adds up verdicts on basis elements would be wrong by these.
- **Blind test by dimension**, new: in each degree, forced permanent cycles ≤ those in print, and rank of the forced deaths ≤ the printed rank. Charts of Isaksen–Wang–Xu to stem 90, not an input; 2,401 degrees can be compared (in the others the
  charts leave out towers of $h_1$). **No violation.** The same count with verdicts on basis elements alone is violated in 38 degrees, each time because of a sum. The test itself was corrected four times before it could read the charts (two sources with one target, targets in
  towers of $h_1$, second rows called "again", targets without a name); the rules were not changed after it.
- By name: 438 of 461 differentials as before, 473 instead of 472 of 565 permanent cycles, no contradiction.
- **Proof trees:** all 15,618 derived facts follow from their premises alone, 3,251 of them on sums.
- Time 160 seconds on one core and 1.5 GB, against 115 seconds before.
- Of 13 changes to the code that take a condition out, the tests find all 13.

## 9. Stage 2: the engine

*Built 2026-12-24 and 25: `scripts/stems/spectra_engine.py` (the rules; no data), `spectra_tables.py` (the spectra, maps, triangle and pairings), `spectra_replay.py`, `spectra_blind_test.py`; the old programs are unchanged. The engine has no name yet.
The arguments are ours and nobody has refereed them; the verdicts were only computed. In print are the inputs that are marked so: the classical deaths and $2\theta_j=0$.*

**What it stores.** For every vector $x$ of every degree, not only for a basis: a page to which it survives, a page after which it is gone, and for each $r$ a set that contains every class of $E_2$ that represents $d_r(x)$. For a target: what is proved to be hit before $E_r$, and
what may be hit. "Unknown" is a set that is too large, never a zero. $d_r(x)=0$ is concluded when some element of the set must be zero on $E_r$, a death when 0 is not in the set.

**Spectra.** $S$ and the cofibres $M$ of 2, η, ν are studied; $C\tau$ and $M/\tau$ are tables of known differentials. $\operatorname{Ext}(M)$ over $\mathbb C$ is in no table; it is put together from the kernel and the cokernel of $h_0$, $h_1$, $h_2$, and the map to $M/\tau$ is known only up to a stated space where a lift is not unique.

**The rules**, and what became of the old ones:

| Rule of the engine | Old rules that are cases of it |
|---|---|
| a map forwards and backwards; a product with a permanent cycle is a map | B, T, Z along $i$ and $p$; L, τ, P along products; M along $M\to M/\tau$ and $M\to S$ |
| linearity | the sums of stage 1 |
| a value is a permanent cycle, and what is hit is one | K, D |
| the triangle of τ, with its test for crossings | H |
| the pairing $M\wedge M\to S$ | F and O |
| the full Leibniz rule in $S$ (`product`, 2026-12-27; `stems-procedure.md` §11) | new |
| an input | C |

**Rule E is not a case.** It argues with homotopy groups of $C\tau$, not with differentials. The old program is asked when nothing else is new, and its answers enter as facts with their premises. To stem 96 it gives 3 facts; without it two deaths of the ledger, 57.7.0 and 68.5.0, stay open. The hidden extensions
across τ (`tau_extensions.py`) are not part of the engine either.

**Against the ledger.** Both programs read the stems to 96 and are compared to stem 90, on the names of the ledger:

| | without classical data | with |
|---|---|---|
| open in the ledger | 344 | 221 |
| open in the engine | **185** | **107** |
| of the ledger's open classes, die / survive in the engine | 63 / 96 | 27 / 87 |
| decided in the ledger, open in the engine | 0 | 0 |
| named differentials of the ledger; with another page or value | 3,974; 0 | 4,039; 0 |
| verdicts that disagree | 0 | 0 |
| contradictions inside the engine | 0 | 0 |

- **Sums of stage 1:** all that were decided have the same verdict. Without classical data, 3 more of the open ones to stem 90 survive.
- **Blind test**, page by page and by dimension, against the charts of Isaksen–Wang–Xu, which are not an input: 4,971 of 10,073 degrees can be compared, for every $r$. **No violation.** Without classical data the rank of the forced deaths is 1,838 of 2,040 in print, with it 1,939; 4,467 and 4,710 degrees are decided. *(Corrected in §10: the charts were read without their second rows; read in full, print has 2,047, still without a violation.)*
  The older test *by name* reports three permanent cycles that die in print ($D_2'$ and $h_0x_{76,6}$) or another page ($h_1X_1$, $h_1^2X_1$). These were looked at one by one: our basis vector is the sum with a second class, which lives longer in print as well, for instance $\tau^2B_5+D_2'$; the test by dimension has these degrees and agrees.
- **Replay:** all 923,182 facts follow from their premises alone, and all 941,387 with classical data.
- **Where the gain comes from.** Of the 159 classes decided without classical data, only 12 have a proof that uses a fact carried from the sphere into a cofibre. The others come from the finer bookkeeping: all vectors, and sets of possible values that several rules narrow in turn. (This counts the proof that was found; there may be others.)
- **The end of the range matters.** With stem 90 as its last one, the engine leaves up to 14 classes open, most of them in the stems 84 to 90, that a ledger to stem 112 decides, for instance by a product with $d_0$ that lands in stem 100. A run has to go well beyond the stems one wants.
- **To stem 112**, without classical data and without rule E: of what the ledger decides there, one class stays open (it needs rule E); 378 of its open classes are decided, and 787 stay open. 80 τ-multiples of the ledger were not listed in that run, as its list of weights was still too short; to stem 96 this is repaired and nothing is missing.

**Size.**

| last stem | facts | seconds | memory |
|---|---|---|---|
| 62 | 92,000 | 19 | 0.75 GB |
| 96 | 923,000 | 167 | 2.5 GB |
| 112, without rule E | 1,898,000 | 332 | 3.8 GB |
| ledger, 96 | | 50 | 1.0 GB |

One core each, with other programs running. Python is enough for these four spectra. The groups of the sphere have dimension at most 5 here; the engine lists all vectors of a degree, so the cost doubles with each dimension, and that, not the language, is what stage 4 will meet first.

**Simpler or stronger?** *Stronger, clearly.* *Simpler in its rules, not in size:* the rules are 1,140 lines that name no spectrum, and a new spectrum is data; the data take 590 more, and the readers of the tables and rule E are still those of the old programs. The old programs together have 6,400 lines, of which
these readers and the hidden extensions are a part that stays. A single proof is longer (median 112 facts for the 159).

**Not checked, or not done.** The proofs that the rules hold are not written out in one place: for the triangle in `proofs/tau-multiples.md` §1, for the pairing in `stems-procedure.md` §5, for the rest they are the usual naturality and linearity. The replay checks the program against itself, not the rules or the tables. The new verdicts are not compared one by one with the literature. Between stem 90 and 112 nothing was blind-tested.
Of 31 changes to the code that take a condition out, the tests find 29; the other two change no result.

**The engine is the reference** (Konrad, 2026-12-25). New rules go into the engine only. The old ledger is kept as it is, as a test: `scripts/stems/ledger_in_engine.py` ends with an error if a class that the ledger decides is missing, open or different in the engine, if a named
differential has another page or value, or if a classical verdict is lost. It needs the tables, which are not in the repository, so CI runs only its unit tests; it is to be run after every change of a rule, with the replay and the blind test. Nothing from the engine has entered the atlas, and
`data/ext/stem-bounds-2.json` is unchanged; that remains a decision of its own.

- **The engine's `ledger.csv` takes the place of the old one** as input of `ext_pages.py`, `stem_report.py`, `cofibre_published.py`, `hidden_extensions.py` and the blind tests. For this its columns `classical` and `rests_on` had to be filled. In a weight below all τ-torsion of a stem and its neighbours
  the sequence is the classical one, so the verdict there is the classical verdict. The column says "dies" only where the page in `detail` is also the classical page; the old column did not promise that where rule C took part (51.12.0: $d_3$ on $\tau x$, $d_4$ on $\tau^2x$).
  A verdict that rests on the classical deaths is marked `+C`, as `ext_pages.py` must not read back what it wrote.
- **Result of the test** to stem 90, both programs run to stem 96: all 9,652 classes of the ledger are as in the ledger or better, without and with classical data.
- **The readers, on the old and on the engine's ledger** (without classical data). `ext_pages.py` gets 156 classical differentials $d_r$, $r\ge3$, to stem 90 instead of 75; the 75 are among them, and all 156 have the same page in the classical chart of Isaksen–Wang–Xu, which is not an input. It should be given the run
  *without* `--classical`: with it nearly everything is marked `+C`, and 25 are left. `hidden_extensions.py` calls 37 of 52 extensions forced instead of 31.
- **What it would do to the bounds**, tried with `ext_pages.py` on the published charts and the ledger alone, not with all inputs of the atlas's bounds: stem 94 falls from 10 to 9, 95 from 21 to 19, 96 from 16 to 15. These are upper bounds for the number of classes on $E_\infty$. Nothing of this is entered.
- **Found on the way, not repaired:** `cofibre_published.py` adds up the deaths of *basis elements* after $d_2$. Two of them with one value count twice, so its line "classes left, at most" can be too small (§8, "What the count of deaths was worth"). It has to count ranks.
- **Still on the old ledger:** `tau_extensions.py`, the hidden extensions across τ, reads its proof trees (`facts.csv`). Until it is moved, that part does not profit from the engine.

```bash
uv run python scripts/stems/spectra_tables.py --tables DIR --cofibre DIR --complexes DIR --products DIR --duality orders --groups FILE --groups-cofibre DIR --max-stem 96 --out OUT
```

```bash
uv run python scripts/stems/spectra_blind_test.py --reference DIR --classes OUT/classes.csv
```

The replay takes the options of the first command, without `--out`, and `--facts OUT/facts.csv --jobs 3`.

The ledger as a test, both runs with the same options and the same `--max-stem`:

```bash
uv run python scripts/stems/ledger_in_engine.py --ledger LEDGER/ledger.csv --engine OUT --max-stem 90
```

## 10. Stage 3: the Leibniz rule and the Mahowald trick

*Built 2026-12-25: the rule `leibniz` in `scripts/stems/spectra_engine.py`. In print are Theorems 6.1 (Generalized Leibniz Rule) and 6.12 (Generalized Mahowald Trick) of LWX, read there with Definitions 5.4 and 5.9, Proposition 5.10, Corollary 6.23 and Examples 6.7, 6.8, 6.19. They are classical and have conditions on crossings.
The statement below is ours, over $\mathbb C$, and nobody has refereed it; the counts were only computed.*

**Why no fact "extension along $f$" is needed.** In LWX an extension of $v$ along $f$ on some page is found from a differential $d(z)=g(b)$ in the cofibre of $f$, $z$ lying over $v$ (6.12), and is then put into the Leibniz rule (6.1). The engine already keeps, for every $z$ in the cofibre, a set
that contains all values of $d_r(z)$. So the two theorems can be read as one step from differentials to differentials, and the plan's fact kinds `extension` and `no_crossing` (§3) are not built.

**Statement.** Let $A\xrightarrow{f}B\xrightarrow{g}C\xrightarrow{p}A$ be a cofibre sequence, $p$ lowering the stem by one, such that $E_2$ is exact at each place, $f$ on $E_2$ possibly raising the filtration. Let $x\in E_2(A)$ survive to $E_r$ and let $v\in E_2(A)$ represent $d_r(x)$. Then one of these holds:

- there are a $j\ge0$ and a $b\ne0$ in $E_2(B)$ such that $f(x)$ survives to $E_{r+j}$, $b$ represents $d_{r+j}(f x)$, and, if $j=0$, $b=f(v)$; if $j>0$, $f(v)=0$ and some $z\in E_2(C)$ with $p(z)=v$ survives to $E_{j+1}$ and has $d_{j+1}(z)$ represented by $g(b)$;
- $f(x)$ is a permanent cycle, $f(v)=0$, and for every $j>0$ some $z$ over $v$ survives to $E_{j+1}$ with $d_{j+1}(z)=0$.

*Argument.* Work with the filtered objects (λ-modules) of the Adams towers; $\pi(\,\cdot/\lambda)=E_2$. That $x$ survives to $E_r$ with value $v$ means $\delta(x)=\lambda^{r-2}a$ for the boundary $\delta$ of $\lambda$ and some $a\in\pi(A)$ with leading term $v$; by changing $a$ by
$\lambda^{r-2}$-torsion each representative $v$ of $d_r(x)$ occurs. Then $\delta(fx)=\lambda^{r-2}f(a)$. Let $f(a)=\lambda^jb'$ with $j$ as large as possible, $b$ the leading term of $b'$. So $\delta(fx)=\lambda^{r+j-2}b'$, which says that $b$ represents $d_{r+j}(fx)$. If $j>0$, the
relation $f(a)=\lambda^jb'$ is a commuting square from $\lambda^j\colon S\to S$ to $f\colon A\to B$; on cofibres it gives an element of $\pi(C/\lambda^j)$ that goes to $a$ modulo $\lambda^j$ under $p$ and has boundary $g(b')$. Its leading term is $z$. If $f(a)$ is divisible by every power of λ, the same holds for every $j$. ∎

What is used without proof here: that the towers of $S$, $C\tau$, $C2$, $C\eta$, $C\nu$ over $\mathbb C$ form such cofibre sequences (classically LWX, Proposition 3.17, from exactness in homology), and convergence.

**Crossings.** The condition of LWX is replaced by keeping all candidates. For each possible $v$ and each $j$ the engine takes all $b$ with $g(b)$ among the possible values of $d_{j+1}(z)$, for all $z$ over $v$. A crossing in their sense is such a $b$, often one with $g(b)=0$, that is a multiple of $h$. If a $b\ne0$ may
have been hit before $E_{r+j}$, then $f(x)$ may go on, and the engine says nothing after that page. If several $v$ represent the same $d_r(x)$, each gives a valid answer, and they are intersected.

**Three ways to read it**, all in the one rule: what $x$ and $C$ say about $f(x)$ (the Leibniz rule); which $v$ cannot be $d_r(x)$, as no case is left; and, if $v$ is certain, what $f(x)$ says about the $z$ over $v$, up to the differentials on the classes $g(c)$ by which they differ. **And three rotations**: from $S$ along $h$, from $S$ to $M$, and
from $M$ to $S$, for each of $h=\tau,h_0,h_1,h_2$. The older rule for the triangle of τ stays, as it follows a value exactly and not only up to what is hit.

**LWX Example 6.8**, on our tables, the rule alone: told $d_2(h_4)=h_0h_3^2$ and that the class over $h_0h_3^2$ in $C2$ is a permanent cycle, it leaves $d_3(h_0h_4)\in\{0,h_0d_0\}$. Without the condition the theorem would give 0, which is false. The crossing is $h_0d_0$, which goes to 0 in $C2$. The test suite has it, with and without $d_0$.

**What it gives.** Stage 2 against stage 3, same tables, both runs to stem 96, basis elements of $S$ in all studied weights:

| | without classical data: stage 2 | stage 3 | with: stage 2 | stage 3 |
|---|---|---|---|---|
| open, stems 0 to 90 | 542 | **442** | 280 | **217** |
| of these now die / survive | | 68 / 32 | | 23 / 40 |
| open, stems 91 to 96 | 345 | **287** | 192 | **125** |
| open among the names of the ledger, to stem 90 | 185 | **157** | 107 | **84** |
| verdicts lost; contradictions inside the engine | | 0; 0 | | 0; 0 |
| rank of the forced deaths, of 2,047 in print | 1,838 | **1,906** | 1,939 | **1,961** |

- **Blind test**, page by page and by dimension, charts of Isaksen–Wang–Xu, not an input: 4,971 of 10,073 degrees compared, **no violation**, 4,561 and 4,770 degrees decided.
- **The reader of the charts had a fault, and it was found by a violation.** The first run was reported wrong at (86,17), weights 43 to 45: the engine has a $d_3$ or $d_4$ there, the reader saw none. The chart does have it, in a second row ("again") of the same class: $d_3(\tau\Delta^2h_1e_0g)=\Delta^2h_1c_0d_0^2+\tau^4e_0^5$, and the first
  summand is killed by τ. The classical chart says the same, $d_3(\Delta^2h_1e_0g)=e_0^5$. The reader (`vector_blind_test.py`) skipped such rows and now reads them as a second summand, or as a longer differential if the filtration of the target says so ($h_2^2H_1$ at (68,7), $d_7$). Print then has 2,047 deaths instead of 2,040, so the
  test is stricter for permanent cycles. The rule was not changed after it. Stage 2 passes the corrected test too.
- **The old ledger as a test:** 9,652 of 9,652 classes, without and with classical data.
- **Classical differentials** for `ext_pages.py`, $d_r$ with $r\ge3$ to stem 90, without classical data: 171 instead of 156, all with the same page in the classical chart.
- **The bounds** do not move: tried as in §9, stems 94, 95, 96 stay at 9, 19, 15.
- **Replay:** all 1,050,828 facts follow from their premises alone, and all 1,058,022 with classical data.
- **Which sequences matter**, seen at stem 62, where stage 2 leaves 36 classes open: 28 with the rotations of τ alone, 26 with those of 2, η, ν alone, 23 with all.
- **Exactness** of the twelve maps in their sequences was checked in all degrees that are used, about 33,700 for each map. It fails in 8 degrees of stem 0, at filtration 233 and more, where the table ends. If no $z$ lies over $v$, the engine calls that unknown.
- **Mutations:** of 30 changes to the new code and the reader that take a condition out, the tests find 26. The other four only make the rule say less.
- **Cost:** about 550 seconds instead of 170 to stem 96, with two runs at a time, and 2.8 GB; 1,050,000 facts.

**What was not built.** Extensions as facts of their own, so nothing is said about homotopy groups. The general Leibniz rule for a map without a cofibre among our spectra, for instance a product with $d_0$ or $h_3$: there a crossing can not be seen. $M/\tau$ as cofibre of τ on $M$, as we have no map $M/\tau\to M$ in the tables. An iterated form, that follows a
value through several maps exactly.

**Not checked.** The new verdicts are not compared one by one with the literature; those in stems 91 to 96 are not blind-tested. Nothing was run to stem 112. The option `--no-leibniz` gives the engine of stage 2.

## 11. Before stage 4: one small run, measured

*2026-12-25, on Konrad's word: one complex in a low range. Nothing of it is in the engine or in the atlas. Labels: [measured], [extrapolated].*

**Which complex.** $C\sigma$, the next one with two cells. No run of `cmot` is needed: over ℂ the engine builds $\operatorname{Ext}(M)$ from the products by $h_3$, which are in the tables. Only $M/\tau$ is new, and `algnov` gets it from the sphere's differentials as for η and ν:
$BP_*(C\sigma)=A\{1,y\}$ with $y=q_1^4+2q_1q_2$, and $\eta_R(y)-y$ generates $\operatorname{Ext}^1$ in degree 4 (order 16). The change is about 30 lines in a copy of `algnov`, not committed there. (Ours, unrefereed, like the argument for the other three.)

**The run** [measured], stem 61, $s\le41$, $d_r$ with $r\le14$, 4 threads, with `cmot` running beside it: 8 seconds, 166 MB; about 3 of the 8 seconds are for $C\sigma$, the others for the sphere. Naming and checking take 10 seconds more.

**Checks**, to stem 60: the dimensions agree with kernel and cokernel of $h_3$ in all 3,031 degrees; both cell maps are exact, linear over $h_0,\dots,h_3$ and commute with all $d_r$. The sphere of the same run equals the older table row for row to stem 59. The changed program gives for $C\nu$ the old classes, maps and differentials;
where products or permanence differ, the short run knows less at its end.

**Cost further out** [extrapolated from the runs of 2026-12-23 to the stems 60 and 116; may be wrong by a factor of 2]. The top cell is in stem 8, so stem $n$ of the sphere needs stem $n+8$ of $C\sigma$.

| the sphere to stem | $C\sigma$ to stem | `algnov`, 4 threads | memory |
|---|---|---|---|
| 90 | 99 | 4 minutes | 2 GB |
| 96 | 105 | 6 minutes | 2.5 GB |
| 107 | 116 | 11 minutes | 4 GB |

The engine then takes longer: to stem 60, 52 seconds with four complexes and 36 with three (two runs at a time), 0.9 GB instead of 0.8. For stem 96 that suggests about 14 minutes and 3 to 4 GB.
The dimension is at most 8 in one degree of $C\sigma/\tau$ to stem 60, so listing all vectors is still possible there.

**The gain is not known.** To stem 60 the engine leaves 9 classes open, with $C\sigma$, without it, and with no complex at all: the range is too short. Without the hidden extensions of $C\tau$ as input there is something to see:

| complexes | none | $C2$ | $C\nu$ | $C\eta$ | $C\sigma$ | first three | all four |
|---|---|---|---|---|---|---|---|
| open to stem 60 | 12 | 12 | 12 | 9 | 9 | 9 | 9 |

So $C\sigma$ alone gives three correct verdicts, the same number as $C\eta$, and nothing beside the others. No contradiction in any of these runs. Whether it gives more where 442 classes are open, only the run to stem 99 or 105 can tell.

**More than two cells** are another matter: there $\operatorname{Ext}(M)$ over ℂ is not given by products on the sphere alone, since it needs the products on $\operatorname{Ext}$ of a complex with two cells, which we do not have. That is a program to write, or a run of `cmot` for such a complex. Not measured.

## 12. Stage 4, first complex: $C\sigma$ to stem 105

*2026-12-25, on Konrad's word. Everything here was only computed; the argument for $BP_*(C\sigma)$ (§11) and the rules are ours and unrefereed. Nothing of it is in the engine's code or in the atlas.*

**Result: next to $C2$, $C\eta$ and $C\nu$, the complex $C\sigma$ settles one more class to stem 90, with its two τ-multiples, and none in the stems 91 to 96.**

| open basis elements | without $C\sigma$ | with | without, classical data | with, classical data |
|---|---|---|---|---|
| to stem 90 | 442 | **439** | 217 | **214** |
| stems 91 to 96 | 287 | 287 | 125 | 125 |
| time, stem 96 | 10 minutes | 42 minutes | 9 minutes | 50 minutes |
| memory | 2.8 GB | 3.7 GB | 2.8 GB | 3.7 GB |

- **The class** is 67.5.2, in stem 67, filtration 5, weight 35: $d_2$ is not zero. The engine reads it from $d_2$ in $C\sigma/\tau$ on the class over it in stem 75. Then $\tau\cdot67.5.1+67.5.2$ survives to $E_6$, before only to $E_2$.
  Print agrees and has it already: $d_2(n_1)\ne0$ and $\tau Q_3$ survives. The rank of the forced deaths does not grow (1,906 and 1,961 of 2,047), because $d_2$ has rank 1 in this degree and that was known from $\tau\cdot67.5.1$; new is which sum survives $d_2$.
- **Tests.** No contradiction; blind test without violation; the ledger test 9,652 of 9,652 without and with classical data; no verdict lost. Replay: all 1,794,415 facts follow from their premises alone, and all 1,800,207 with classical data. `spectra_replay.py` ran out of 7 GB on so many facts; a variant that reads them from the file on demand needs 5.4 GB with 4 processes, and 6 to 9 minutes.
- **The run of `algnov`:** 3.5 minutes on 4 threads, 2.3 GB. In the tables to stem 104 the dimensions are right in all 14,842 degrees, both cell maps are exact, linear and commute with the differentials, and the sphere of this run equals the older table row for row to stem 103.
- **No limit of the engine explains the small gain to stem 90.** It lists no group of more than $2^{12}$ elements and so skips 241 degrees of $C\sigma/\tau$, from stem 84 on. None of the 439 open classes, their possible targets, or the places over them in $C\sigma$ is such a degree. For the stems 91 to 96 this was not looked at.
- **The estimate of §11 was wrong for the engine**: 14 minutes expected, 42 needed (one run at a time, `cmot` beside it). For `algnov` it was right within the factor 2.

**Decided (Konrad, 2026-12-25): $C\sigma$ stays out of the standard run for now.** One class for four to five times the time is too little; the tables can be made again in four minutes. The change to `algnov` is kept as a patch outside the repository, not committed there. This says nothing about complexes with three and more cells.
