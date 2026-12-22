# The stable stems beyond 90: what the atlas's programs would have to compute

> **Plan, 2026-12-22, decided in part.** Konrad asked for one plan over the four pieces that were examined on
> 2026-12-22 in sessions of their own. Decided here: the three stages of §2, which program adapts to which (§2.1), and
> the interchange format of §3, as the shape of the work. The exact chain map of milestone 1 was open when this note was
> written and was built the same evening; §5 says what it cost and what it settled. Not decided, and marked in §6: the
> order of the milestones from 2 on, and how the atlas may publish a value that only its own programs have computed.
> The reports behind this plan are local and
> gitignored (`private/tau-bockstein-2026-12-22/`, `private/toda-brackets-2026-12-22/`,
> `private/sseq-prs-2026-12-22/`, `private/novikov-prototype-2026-12-22/`); what they settled is repeated here, so this
> note stands on its own.

How sure each statement is: **measured** = run on this machine on 2026-12-22, the report says where; **read** = read at
the locator given; **ours** = an argument of this plan, not checked by anyone.

## 1. Where the atlas stands

| | |
|---|---|
| Ext over $A_{\mathbb C}$ at 2 | to stem + filtration 231, so classically complete to stem 153, over $\mathbb C$ to 115; with weight, τ-torsion order and the products by $h_0,\dots,h_7$ (`cmot`, the fork of `sseq`) |
| The cofibre of τ | $E_2$ and all differentials to stem 150, in 21 minutes (`algnov`); its classes have names since 2026-12-22 |
| Products, Massey products | on our own resolution and on $C\tau$, in the fork's `master`; 486,753 products to degree 100 in 3 s, all 46 testable published brackets reproduced (measured) |
| The join of the two bases | by an exact chain map, every class through stem 96 with exactly one image, 3 s to stem + filtration 100 (measured, 2026-12-22 evening) |
| What the atlas says | upper bounds for the 2-primary stems 91 to 152, 26 of them lowered on 2026-12-22, with the 21 places behind the weakest of them named on `/ext/large/` |

What is missing is not a spectral sequence. The literature's method (Gheorghe–Wang–Xu, seven steps) needs, for each
class, to know *which* class it is; `algnov` and `cmot` compute in bases that have nothing to do with each other.

## 2. Three stages, not one program

Decided: three programs, files between them.

| Stage | What it computes | Where | One run |
|---|---|---|---|
| 1 | the resolution over $A_{\mathbb C}$, Ext, the $\mathbb F_2[\tau]$ barcode, products, Massey products, products on $C\tau$ | `cmot`, Rust, in the fork; it owns the 16 GB resolution | minutes to hours, graphics card |
| 2 | the algebraic Novikov spectral sequence with its differentials, named generators, products | `algnov`, Rust, its own repository, over $BP_*BP$ | about 20 minutes, 11 GB |
| 3 | the join of the two bases, the step back to the sphere, hidden τ-extensions, the bounds, and the ledger of what is forced and what is open | the atlas, Python | seconds |

Why not one binary. Stage 3 is where the mathematics is decided, and it is rerun whenever an argument changes; it must
never cost a resolution. It must also be reviewable as a diff, which Rust in another repository is not. Why not more
stages: the join compares the two resolutions, so it belongs inside one of the two programs and not to a program of its
own (§2.1 says which).

Each stage writes a file that carries its own provenance — program, commit, date, the range computed — because the
atlas's values have to name where they come from.

### 2.1 Which program adapts: `algnov` speaks `cmot`'s basis

Decided. `algnov` translates its output into the basis of stage 1; stage 1 learns nothing about $BP_*BP$. Four reasons,
in the order that matters:

1. **The basis that counts downstream is the one the products live in.** Naming a class, propagating by Leibniz and
   deciding whether a class is in the image of $i_*$ all need products and Massey products, which exist only on stage
   1's resolution. `algnov` has none. Translating the other way would mean carrying every product across the join
   instead of carrying the differentials once.
2. **The translation already exists in that direction.** The chain map compares `algnov`'s resolution with the stored
   motivic one modulo τ, so it lives where `algnov`'s own resolution is. It is written and tested.
3. **The reverse means reimplementing `algnov`.** Emitting "algnov data" from stage 1 would mean building the algebraic
   Novikov filtration there, losing the lift that makes `algnov` take 21 minutes.
4. **The fork should stay close to upstream.** `cmot` tracks `sseq`; $BP_*BP$ machinery in it is divergence to be paid
   for at every merge, and it would make the one piece that could ever go upstream unmergeable.

So the data flows stage 1 → stage 2 → stage 3: `cmot` emits classes with products, `algnov` reads them, matches its own
classes against them and emits differentials already in `cmot`'s basis, and the atlas reads both. `algnov` depends on a
*file* of stage 1, never on its code or its 16 GB resolution.

## 3. The interchange format, before more code

Two tables, versioned, defined by stage 1 and read by the stages after it:

- **classes**: stem, filtration, weight, index, name, τ-torsion order, products. Written by stage 1, read by stages 2
  and 3.
- **differentials**: source, target, length, and what justifies it, the source and target being classes of the first
  table. Written by stage 2, read by stage 3.

Stage 1 owns the first table because it owns the basis (§2.1). This is the thing to fix first: the present blocker is
exactly that the two programs' bases are unrelated, and a second pair of programs grown without a common format would
repeat it.

## 4. The step back to the sphere, exactly

From the cofibre sequence $S^{0,-1}\xrightarrow{\tau}S^{0,0}\xrightarrow{i}C\tau\xrightarrow{p}S^{1,-1}$, with
$i_*$ reduction mod τ. Let $x$ survive for the motivic sphere, $\bar x=i_*x\neq0$, and $d_r(\bar x)\neq0$. Then $x$ does
not survive, so some $r'\leq r$ has $\tilde d_{r'}(x)\neq0$, and either $r'=r$, when the target is determined modulo
$\tau\,\mathrm{Ext}$, or $r'<r$, when the target is τ-divisible. (read: Gheorghe–Wang–Xu §1.3)

Not forced, and this is the whole difficulty: the length $r'$; the target modulo τ; whether a class of $C\tau$ is in the
image of $i_*$ at all; the hidden τ-extensions; and the ad hoc arguments of their step (5), which is Toda brackets and
shuffling. **"The step is algorithmic" is false**; what is algorithmic is the bookkeeping around it.

Why the bounds already work without any of this: every Adams differential out of stem $n$ lands in stem $n-1$, whatever
its length, so a stem-wise count is insensitive to $r'$. Naming a class needs the length; bounding a stem does not.

## 5. The milestones

1. **Close the join — done on 2026-12-22, the evening this note was written.** Products and threefold Massey products on
   $C\tau$, with both maps between sphere and cofibre, are in the fork's `master`; the long exact sequence is exact to
   degree 40 and a million products take 5 seconds (measured). The exact chain map, which was the open question, turned
   out to be cheap: 3 s to stem + filtration 100, 18 s to 120, 3 minutes to 140 (measured). It compares `algnov`'s
   resolution with the stored motivic one modulo τ; linearity over the $h_i$ carries the images up the $h_1$-towers.
   Every class through stem 96 now has exactly one image in both maps, the comparison is an isomorphism in all 12,020
   degrees tested, and all 16,414 images the earlier condition-based method had fixed agree — where that method left
   several candidates, the exact one is always among them. The $h_1$-towers, which the condition-based map could not
   reach, are no longer a problem. Open in the output: 13 published names still do not fit, and matching `algnov`'s
   classes to stage 1's in degrees with several classes still needs products on the `algnov` side (§2.1).
2. **The transport engine, in stage 3** (estimated one to two weeks). Per differential of $C\tau$: decide whether the
   source is in the image of $i_*$, emit the forced differential of the sphere with $r'\leq r$ and its target modulo τ,
   and record the ambiguity. Hidden τ-extensions come out of the same barcode pass, because a class of order $\tau^k$ is
   a bar of length $k$ and the connecting map reads its ends.
3. **The open list.** The explicit list of what does *not* follow formally. This is the real deliverable: the atlas has
   no such list today, and it is what says where an expert argument is needed.
4. **Lower bounds**, to meet the upper ones: the image of $J$, known families, products. A stem becomes a value only
   where the two meet.
5. **Not mechanisable**: step (5). Published computations spend most of their effort there. The bracket track is paused
   (2026-12-22); the Moss-hypothesis checker it proposed depends on the transport engine of milestone 2, not on any
   adapter of `sseq` pull request 289.

## 6. For Konrad

1. **The next milestone.** The join is closed (§5.1), so the transport engine of §5.2 is what stands between the atlas
   and differentials of its own. It is the largest single piece of this plan, and nothing else in the plan depends on
   anything but it.
2. **Publishing.** A value that only the atlas's own unreviewed programs have computed has no rung on the ladder of
   `docs/VERIFICATION.md`: it is not `citation_checked`, and `status` is meant to be the state of mathematics, not of
   this atlas. The bounds solved this by being bounds and by naming what each rests on. A differential or a group would
   need a decision.
3. **Upstream.** `sseq` pull request 289's higher pages are wrong from stem 40 — the first bidegree of a positive stem
   with a class of τ-torsion order 2, $h_2e_0g$ at (40, 9), reported as surviving, while its own tests stop at stem 8.
   Telling the maintainer costs half a day and would be the atlas's first contact with that project.

## 7. What was examined and dropped

- **Pull request 289 of `sseq`** computes the *algebraic* τ-Bockstein spectral sequence, step (1) of the seven, from
  $\mathrm{Ext}_{A_{\mathbb C}/\tau}$ to $\mathrm{Ext}_{A_{\mathbb C}}$. It computes no Adams differential of any sphere
  and cannot. Its $E_\infty$ is too large in 62 bidegrees of the stems 40 to 60, never too small (measured). The atlas's
  own `cmot_table.py` computes the same object exactly and much further, as the $\mathbb F_2[\tau]$ barcode.
- **Pull request 290** can report a nonzero answer for a product that is zero and answered for a bracket that is not
  defined (measured). Its ideas were not taken over; the products in the fork are the atlas's own.
- **Classical Toda brackets** can check the literature — eleven were reproduced — but cannot extend it, because every
  value beyond stem 90 carries τ.
