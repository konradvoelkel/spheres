# A general engine for several spectra

> 2026-12-24, begun the same day: Konrad wanted to go on with it, so the condition of §2 no longer holds it back. **Stage 0 is done** (§7). The state of the other stages is in §4.
> Option 1, the ledger extended, is in `stems-procedure.md` and `tau-extensions.md`; it stays the reference.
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

Not before the cheap gains are used up: rows 3 and 4 of `stems-procedure.md` §7, and extensions as facts that rule E reads (`tau-extensions.md` §7). Begin when one of these holds:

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

Vectors matter: the trap of `tau-extensions.md` §4 (a sum lives longer than its summands) and the 8 permanent cycles that are known only up to a sum both come from verdicts on basis elements.

**Rules**, few and general: naturality, linearity, Leibniz for a pairing, exactness of a triangle, the two theorems of LWX. The special rules of today should come out as cases, and that is the first test: B, T from naturality for $C\tau$; M from the triangle of 2, η, ν; F from the pairing.

**Synthetic or not.** To work over $\mathbb C$ with $C\tau$ as one of the spectra fits our tables. A purely classical engine would be smaller but would lose the best source of differentials that we have.

## 4. Stages

Each ends with a test, and the work can stop there with something useful.

| | Stage | Test | Needs |
|---|---|---|---|
| 0 | *Done, §7:* read arXiv 2412.10876; compare its format and its proofs with ours | a page in this note: what they have, what we would add | reading only |
| 1 | Verdicts on vectors, in the present ledger | same results as today, and the 8 sums become facts | existing tables |
| 2 | The engine for $S$, $C\tau$ and the cofibres of 2, η, ν | gives at least everything of the ledger to stem 90, no contradiction, blind against print | existing tables |
| 3 | The Leibniz rule and the Mahowald trick with crossings | LWX Example 6.8 (false without the condition) is refused; blind gain counted | existing tables |
| 4 | More complexes: two and three cells from 2, η, ν, σ | gain per complex to stem 90; keep only those that give something | **new Ext runs, to be asked for** |
| 5 | mmf, or tmf classically | IWX Tables 7 to 9, rows with the reason "mmf" | the map to Ext over $A(2)$, partly new runs |
| 6 | Brackets from a fixed list of entries, with indeterminacy | the 7 missed differentials whose reason is a shuffle | stage 3 |

Stages 0 and 1 are worth doing by themselves. Stage 2 is the point of decision: if the new engine is not clearly simpler than the ledger with its rules, stop there.

## 5. What can go wrong

- **Size.** The ledger has 47,000 facts for one spectrum. With maps in both directions the number of facts and of repeated passes grows with every complex. Measure in stage 2 before anything is added; Python may not do.
- **Crossings** are statements that something does *not* happen, so they need complete knowledge of whole degrees, and "unknown" is the normal case beyond stem 60. In the exactness rule an open class already spoils most of the counts there.
- **Two engines.** While both exist, their results must be compared, not merged. The ledger stays the reference until stage 2 has passed.
- **Trust.** Our rules M, F, H, E, K and those for extensions are unrefereed. A general engine should rest on published theorems where they exist, and the plan should not start with the hope that more code replaces a reader.

## 6. To be asked of Konrad when it starts

1. The runs of stage 4: which complexes, how far, on which machine. Measure one small case first.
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

1. $C	au$, weights, or anything over $\mathbb C$. The classes killed by a power of τ and their differentials are not visible there, and the rigid input that starts our ledger is not used.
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
