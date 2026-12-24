# A general engine for several spectra: a plan for later

> 2026-12-24. **For later** (Konrad: "1 now, plan 2 for later"). Nothing here is built. Option 1, the ledger extended, is in `stems-procedure.md` and `tau-extensions.md`.
> Not read yet, and first to read: the companion paper on the machine of Lin, Wang and Xu, arXiv 2412.10876. LWX below is arXiv 2412.10879v2.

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
| 0 | Read arXiv 2412.10876; compare its format and its proofs with ours | a page in this note: what they have, what we would add | reading only |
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
