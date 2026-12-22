# The stable stems beyond 90: what the atlas's programs would have to compute

> **Plan, 2026-12-22, decided in part.** Konrad asked for one plan over the four pieces that were examined on
> 2026-12-22 in sessions of their own. Decided here: the three stages of §2 and the interchange format of §3, as the
> shape of the work. Not decided, and marked in §6: the exact chain map, the order of the milestones after it, and how
> the atlas may publish a value that only its own programs have computed. The reports behind this plan are local and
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
| Products, Massey products | on our own resolution, in the fork's `master`; 486,753 products to degree 100 in 3 s, all 46 testable published brackets reproduced (measured) |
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
stages: a rigorous join needs the resolution itself, so it belongs to stage 1 and not to a program of its own.

Each stage writes a file that carries its own provenance — program, commit, date, the range computed — because the
atlas's values have to name where they come from.

## 3. The interchange format, before more code

Two tables, versioned, written by stages 1 and 2 and read by stage 3:

- **classes**: stem, filtration, weight, index, name, τ-torsion order, products;
- **differentials**: source, target, length, and what justifies it.

This is the thing to fix first. The present blocker is exactly that the two programs' bases are unrelated, and a second
pair of programs grown without a common format would repeat it.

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

1. **Close the join.** Products on $C\tau$ (estimated under an hour). Then the identification of the two bases. The
   condition-based map built on 2026-12-22 settles 93% and 99% of the classes off the long $h_1$-towers to stem 120 and
   leaves most of the towers open; the exact chain map off the resolution would replace it. Measure it at about stem 40
   first.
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

1. **The exact chain map** (milestone 1): spend the measurement, or keep the condition-based join and leave the
   $h_1$-towers open?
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
