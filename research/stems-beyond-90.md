# The stable stems beyond 90: what the atlas's programs would have to compute

> **Plan, revised 2026-12-22 (night).** Decided by Konrad: three stages with files between them (§2), and that the revised plan is handed out as
> jobs (§5). Open for him: §6. Changed against the version of the same evening: the join of the two bases is done (§1); `algnov` does have
> products, by the $h_i$; it reads the stored resolution of `cmot`, not only a table; the top cell of the cofibre says something about the sphere
> too (§4). The reports behind this note are local (`private/*-2026-12-22/`); what they settled is repeated here.

How sure each statement is: **measured** = run on this machine on 2026-12-22; **read** = read at the locator given; **standard** = a known theorem
whose locator is still to be looked up; **ours** = an argument of this plan, checked by nobody.

## 1. Where the atlas stands (measured)

| | Range | Program |
|---|---|---|
| Ext over $A_{\mathbb C}$ at 2: weights, τ-torsion orders, products by $h_0,\dots,h_7$ | stem + filtration ≤ 231: over $\mathbb C$ complete to stem 115, classically to 153 | `cmot` |
| Products by any class and threefold Massey products, for the sphere and for $C\tau$, and the maps $i$, $p$ between the two | built; tested to stem + filtration 100 | `cmot_products`, in the fork |
| Adams differentials of $C\tau$, as ranks | stem ≤ 150 | `algnov` |
| The same between named classes, with products by the $h_i$ | stem ≤ 120, filtration ≤ 40 | `algnov`, not published |
| The join: an isomorphism between the two programs' $E_2$ of $C\tau$, by a chain map of resolutions | stem + filtration ≤ 160, 18,224 degrees; carried on along the $h_i$, every class through stem 112 is settled, 251 are open in the stems 113 to 120 | `algnov chain-map`, not published |
| Upper bounds for the 2-primary stems | 91 to 152 | `scripts/ext_bounds.py` |

The 13 published names that did not fit the join are explained. Three rows of the published tables remain, and are on `/dissent/`.

So the input is complete to stem 112, and no longer run is needed for what follows. The step from $C\tau$ to the sphere is built as far as §5 says.

## 2. Three stages

| Stage | What | Where |
|---|---|---|
| 1 | Ext over $A_{\mathbb C}$ and of $C\tau$, products, brackets, the maps $i$ and $p$ | `cmot`, Rust, the fork of `sseq` |
| 2 | the differentials of $C\tau$, written in the basis of stage 1 | `algnov`, Rust |
| 3 | from $C\tau$ to the sphere: what is forced, what is open; the bounds | the atlas, Python |

Not one program: stage 3 is rerun whenever an argument changes, and must not cost a resolution. Every file names its program, commit and range.

**`algnov` adapts to `cmot`**, because all products and both maps live in the basis of `cmot`, and because the join already runs that way: it reads
the stored resolution of `cmot` (`res.bin`) and compares it modulo τ with its own. `cmot` learns nothing about $BP_*BP$. Stage 3 reads tables only.

## 3. The tables between the stages

A class is (stem, filtration, weight, index), the index being the one of stage 1. A sum of classes is a list of indices.

| Table | Written by | Columns |
|---|---|---|
| classes of the sphere | 1 | class, τ-torsion order, name if there is one |
| classes of $C\tau$ | 1 | class |
| maps | 1 | $i$ or $p$, class, image as a sum |
| products | 1 | factor, class, product as a sum, power of τ; for the sphere and for $C\tau$ |
| differentials of $C\tau$ | 2 | page, source, target (both sums), and up to what each is determined |
| permanent cycles of $C\tau$ | 2 | sum, and the range in which this is known |

Stage 1 owns the format. A degree that was not computed must be told apart from a degree that is zero.

## 4. From $C\tau$ to the sphere

$S^{0,-1}\xrightarrow{\tau}S^{0,0}\xrightarrow{i}C\tau\xrightarrow{p}S^{1,-1}$. Two things are forced:

- **Bottom cell** (naturality). Let $x$ survive to $E_r$ of the sphere, and let $\bar x=i_*x$ have $d_r(\bar x)\neq0$. Then $d_{r'}(x)\neq0$ for some
  $r'\leq r$. If $r'=r$, then $i_*d_r(x)=d_r(\bar x)$ on $E_r(C\tau)$. If $r'<r$, then $i_*d_{r'}(x)=0$ on $E_{r'}(C\tau)$: the target is divisible by τ
  up to targets of shorter differentials of $C\tau$.
- **Top cell** (read: Ravenel, *Complex Cobordism*, 2nd ed., Theorem 2.3.4, p. 54). $p$ raises the filtration by one and commutes with the differentials, so $d_r(y)=z$ gives
  $d_r(p_*y)=p_*z$ on $E_r$ of the sphere, which can be zero there.

Not forced: the length $r'$; the target modulo τ; hidden τ-extensions; and what the literature settles by Toda brackets and ad hoc arguments. The step
as a whole is not an algorithm. Its bookkeeping is one: products and the Leibniz rule, linearity over τ, and exactness of the sequence cut the
possibilities down, and the rest is a list.

For a bound none of this is needed: a differential out of stem $n$ ends in stem $n-1$, whatever its length.

## 5. The jobs

Done on 2026-12-22:

- **A.** Stage 1 writes its tables: `cmot_tables` in the fork. Classes, maps and products by the $h_i$ to stem + filtration 232; other products to 100.
- **B.** Stage 2 writes the differentials of $C\tau$ in the basis of stage 1, through stem 112, and proves for which classes all differentials
  vanish: every one through stem 95, all but one through stem 103.
- **C.** Stage 3, the transport: `scripts/cofibre_transport.py`, the blind test `scripts/cofibre_blind_test.py`, and the published differentials as a
  separate layer, `scripts/cofibre_published.py`.

**The blind test.** The published differentials of the sphere (Isaksen, Wang, Xu, through stem 90) are no input of C. Of their 461 differentials whose
source can be named, C forces 386 sources to support one; all 275 targets that can be compared agree. Of their 565 named survivors C forces 253. There
is no contradiction (measured).

**The ledger**, stems 1 to 113, generators of Ext over $\mathbb C$: 9,831 support a differential, 6,203 are permanent cycles, 5,076 are open (measured 2026-12-23, after the rule for ker $i$ was corrected
to test sums of classes). For a
classical stem only the τ-free ones count: 23 of 35 are open in stem 91. No bound of `data/ext/stem-bounds-2.json` gets sharper. Of the open ones 4,368
wait for one argument: every possible target of a differential is divisible by τ, and it is not decided whether it is hit.

**Next**

1. The top cell at the target of a possible differential, for these 4,326.
2. Stem 91 class by class. At most 13 classes are left there: which are they, what is known of each, and which need an argument by a person?

Later, in this order, and not started: the ledger decides which are worth it.

1. Lower bounds: the image of $J$, the known families, products. Upper and lower bound together fix the order of a group.
2. Moss's theorem: checking its hypothesis on crossing differentials for a given Massey product, from the ledger of C.
3. Hidden extensions, which stand between the order of a group and the group.
4. Longer runs of `cmot` or `algnov`, or the prime 3.

## 6. For Konrad

How may the atlas publish a value that only its own unreviewed programs have computed? `docs/VERIFICATION.md` has no level for it. Proposal: the ledger
gets a page beside the bounds, which names what each line rests on, and nothing of it enters the tables of values. C has passed its test, so this is due once a line of the ledger is worth showing.

## 7. Examined and not used

- [SpectralSequences/sseq#289](https://github.com/SpectralSequences/sseq/pull/289) is about the *algebraic* τ-Bockstein spectral sequence, from $\mathrm{Ext}$ of $C\tau$ to $\mathrm{Ext}$ of
  the sphere. The atlas has its result already, as the decomposition over $\mathbb F_2[\tau]$ in `cmot_table.py`. It is not the step of §4.
- [SpectralSequences/sseq#290](https://github.com/SpectralSequences/sseq/pull/290) and [#319](https://github.com/SpectralSequences/sseq/pull/319): the fork has its own products, with the idea of the second.
- Classical brackets reproduce eleven published ones. They do not help beyond stem 90, where the question is motivic.
