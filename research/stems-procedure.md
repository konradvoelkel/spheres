# From Ext to the stems: which arguments are rules, and one procedure for them

> 2026-12-23. **Built and tested blind:** rule F, products in the cofibres of 2, η and ν (§5; `scripts/stems/duality_transport.py`, option `--duality`). It is ours and nobody has refereed it. A second instance of Claude has read §5 on 2026-12-26 and found no fault; $2\theta_4=0$ has a source over $\mathbb C$ since then.
> **Decided** (Konrad, 2026-12-24, §8): the ledger is extended now, a general engine is planned for later (`several-spectra-plan.md`). **Built since:** proof trees and hidden extensions across τ (`proofs/tau-extensions.md`, with the newer numbers).
> **Built 2026-12-27:** the full Leibniz rule, in the engine (§11). **Proposed:** the rest of §4 and of §7. No value of the atlas
> changes through this note, and none of our programs' values beyond stem 90 is entered anywhere.

The question: `cmot` gives Ext over $\mathbb C$, `algnov` the Adams spectral sequence of $C\tau$. What people do after that looks like one trick after the other. Which of the tricks are instances of a rule that a
program can apply to every class, in which order, and what is left for ideas?

Short names: IWX = Isaksen–Wang–Xu, *Stable homotopy groups of spheres: from dimension 0 to 90*, arXiv 2001.04511v3; LWX = Lin–Wang–Xu, arXiv 2412.10879v2. Statements with a locator were read there.
*Since 2026-12-25 the engine of `several-spectra-plan.md` §9 is the reference and this ledger a test of it; the numbers below are those of the ledger.*
The *ledger* is the output of `scripts/stems/complex_transport.py`: one verdict (permanent cycle, supports a $d_r$, open) for each class and τ-multiple.

## 1. The answer in short

- We count **11 kinds of argument** in IWX. Three are rules here already, one of them since this note; four are rules in part; four are not rules here (§2).
- Our rules, blind, to stem 90: **438 of 461** published differentials with a named source (95 %), and **469 of 565** named permanent cycles (83 %; 436, or 77 %, before rule F). No contradiction.
  Hidden extensions by 2, η and ν are the weak place: **32 of 135** to stem 80 (24 %).
- Of the 23 missed differentials, 7 need a relation between Toda brackets, 4 a hidden extension in $C\tau$, 3 a product with a factor that is no permanent cycle; 2 are only "possible" in print too (§6).
- The next rule by count: carry hidden extensions across τ. IWX give τ as the reason for 58 of their 179 extensions by 2, η, ν.
- What stays a matter of ideas: which bracket to shuffle, which other spectrum to compare with, and the last few cases of each stem.

## 2. Inventory

Counted by reading the "proof" column of IWX's tables and, where it names a lemma, the lemma. The assignment is ours (list in the appendix); an argument that uses two methods is counted under the one that decides.
*Differentials* are Tables 6 to 9 ($d_3$ and higher, 250 rows, 53 of which say "zero"), *extensions* Tables 15, 18, 21 (by 2, η, ν, 179 rows), *cycles* Table 5 (37 rows).

*The column "Here" and the numbers of this note are those of 2026-12-23, before `proofs/tau-extensions.md`.*

| | Kind of argument | differentials | extensions | cycles | Here |
|---|---|---|---|---|---|
| 1 | Comparison with $C\tau$ | 80 | 68 | 3 | rule: B1, B2, T0–T3, M; for extensions `hidden_extensions.py` |
| 2 | Linearity over τ | 30 | 58 | 1 | rule for differentials (tau, H); not yet for extensions |
| 3 | $\langle\alpha,2,\theta_j\rangle$ | – | – | 18 | rule since this note: F |
| 4 | Products (Leibniz), multiples of a known extension | 47 | 9 | 5 | in part: L, P, only factors that are permanent cycles, and F |
| 5 | Comparison with tmf or mmf | 55 | 17 | – | in part: rule C, tmf classically; φ over $\mathbb C$ and tmf in the engine (§14); differentials that only mmf has are missing |
| 6 | Counting, exactness, "the only possible source" | 3 | – | – | in part: D, K, E |
| 7 | Moss's higher Leibniz rule for Massey products | 5 | – | – | in part: F, if one entry is $h_0,h_1,h_2$ |
| 8 | Moss's convergence theorem | 8 | 2 | 8 | no |
| 9 | Shuffles and other relations in homotopy | 15 | 18 | 2 | no |
| 10 | Squaring operations (Bruner) | 1 | – | – | no |
| 11 | Hidden extensions by τ, by the exact sequence of $C\tau$ (Tables 12 to 14) | – | (65 more, by τ) | – | no |
| | cited from elsewhere, or left open | 6 | 7 | – | input |

The $d_2$ (Table 4, 347 generators, 182 of them with a nonzero $d_2$) are a class of their own: IWX give $C\tau$ for 158. Classically all $d_2$ can be computed by machine (the secondary Steenrod algebra; from
memory: Baues, Nassau, Chua). The miscellaneous extensions (Table 24, 25 rows): $C\tau$ 10, multiples 7, shuffles 3, tmf 2, cited 2, τ 1.

### The statements, each with an example

1. **$C\tau$.** $i:S\to C\tau$ and $p:C\tau\to S^{1,-1}$ commute with differentials, and the Adams spectral sequence of $C\tau$ is the algebraic Novikov spectral sequence (Gheorghe–Wang–Xu). *Example:* $d_2(D_2')=\tau^2Mh_0^2g$,
   Table 4. The harder form reads a hidden extension in $C\tau$: if $h_0^3x_{78,10}$ were permanent, its hidden ν extension in $C\tau$ would have to come from the sphere, and it cannot (Lemma 5.15).
2. **τ.** $d_r(\tau x)=\tau d_r(x)$; if $\tau d_r(x)=0$, then $\tau x$ has a longer differential, and the cofibre of τ says which. *Example:* $d_2(e_0g)=h_1^2e_0^2$ gives $d_3(\tau e_0g)=c_0d_0^2$ (`proofs/tau-multiples.md` §1).
3. **θ.** Because $d_2(h_6)=h_0h_5^2$, the class $h_6a$ with $h_0a=0$ detects $\langle\alpha,2,\theta_5\rangle$. *Example:* $h_1h_6$ detects $\langle\eta,2,\theta_5\rangle$. Generalized in §5.
4. **Products.** $d_r(xy)=d_r(x)y+x\,d_r(y)$. *Example:* $d_0A'=0$ on $E_5$ and $d_5(A')=\tau Mh_1d_0$, so $\tau Mh_1d_0^2$ is hit before, by $d_4(\Delta h_0^2h_3g_2)$ (Lemma 5.44). The step backwards, from a
   product to a factor, is as frequent as the step forwards.
5. **tmf.** The unit $S\to\mathrm{tmf}$ (over $\mathbb C$: mmf) commutes with differentials. *Example:* $d_4(\Delta^2h_0g^2)=\tau\Delta h_1d_0^2e_0^2$, Table 7.
6. **Counting.** A class that must be zero in homotopy is hit; if one source is left, that is the differential. It hardly ever stands alone: it is the last line of most proofs of the kinds 2, 5, 8 and 9.
7. **Moss's higher Leibniz rule** (IWX Theorem 2.27): $a,b,c$ in $E_r$ with $ab=0=bc$, $d_r(b)a=0=d_r(b)c$. Then $d_r\langle a,b,c\rangle\subseteq\langle d_ra,b,c\rangle+\langle a,d_rb,c\rangle+\langle a,b,d_rc\rangle$, all
   brackets on $E_r$. It says nothing about later pages (Remark 2.30). *Example:* $d_3(\Delta h_2^2h_6)=\tau h_1h_6d_0^2$ (Lemma 5.32).
8. **Moss's convergence theorem** (IWX Theorem 2.16): $a,b,c$ permanent cycles that detect α, β, γ; $ab=0=bc$ on $E_r$; $\alpha\beta=0=\beta\gamma$; no crossing differentials for $ab$ and $bc$. Then $\langle a,b,c\rangle$
   contains a permanent cycle that detects an element of $\langle\alpha,\beta,\gamma\rangle$. A *crossing differential* (Definition 2.14) is a longer one that hits the stem and weight of $ab$ just above it.
9. **Shuffles** (IWX Theorem 2.34, after Toda): $\alpha\langle\beta,\gamma,\delta\rangle=\langle\alpha,\beta,\gamma\rangle\delta$ up to sign, and its relatives. *Example:* $\tau\Delta h_2^2d_0^2e_0$ detects
   $\tau\langle\tau\eta\kappa\bar\kappa^2,\eta,\eta^2\eta_4\rangle=\langle\tau,\tau\eta\kappa\bar\kappa^2,\eta\rangle\eta^2\eta_4=0$, so it is hit, and one source is left: $d_4(\Delta^2h_1h_3g)$ (Lemma 5.45).
10. **Squares.** Bruner's formula for the differentials on $\mathrm{Sq}^k(x)$ in terms of $d_r(x)$; IWX use it in Lemmas 5.5 and 5.16. We have not read his theorem at its source.
11. **Exactness.** $\pi(S)\xrightarrow{\tau}\pi(S)\to\pi(C\tau)\to\pi(S)\xrightarrow{\tau}$ is exact (IWX Theorem 7.1). With $E_\infty$ of $S$ and $C\tau$ known, the classes left over at both ends pair off, and each pair is
    a hidden τ extension.

**LWX** have made four of these into two theorems about a map $f$ and a cofibre sequence, in which "no crossing" is a condition on finite data: the Generalized Leibniz Rule (Theorem 6.1: from $d_r(x)=x_\infty$,
$f(x)=y$ in filtration $m$ and $f(x_\infty)=y_\infty$ in filtration $l$ follows $d_{r+l-m}(y)=y_\infty$, if the extensions and the differential have no crossing) and the Generalized Mahowald Trick (Theorem 6.12, the same for the
three maps of a triangle). Example 6.8 shows that the rule is false without the condition. Their machine applies such rules to many spectra and maps at once and writes its proofs out. Near stem 126 it excludes 101 of 105 possible
targets; the last ones are done by hand with the two theorems (§7 there). The companion paper on the machine, arXiv 2412.10876, was read later (`several-spectra-plan.md` §7).

**Our own work beyond 90** used the same kinds: the stems 91, 92, 93, 97, 109 and 110 come from the data of LWX, the number of cyclic summands from the cofibre of 2 (exactness, kind 11 with 2 instead of τ), one group from tmf
(5), one $d_5$ from $C\tau$ (1). Reading the group off order and number of summands is a rule; it is not written as a program.

## 3. The rules

"Settles" counts all classes and τ-multiples to stem 112 where the rule speaks alone or first (22,844 in all, with rule F). "All" means that the program tries every class.

| Rule | Input | Output | All? | What makes it wrong | State |
|---|---|---|---|---|---|
| B1, B2, T (cells of $C\tau$) | Ext, differentials of $C\tau$, maps $i$, $p$ | death with a page, or permanent | yes | a zero in the table that is only "unknown"; $\ker i$ | have it; B1 9,832 deaths, B2 and T 6,220 permanent cycles |
| D, K (targets) | verdicts | targets are permanent; values excluded | yes | "not zero on $E_r$" needs all that *may* be hit | have it; D 3,456 |
| L, P (products by permanent cycles) | products by 30 factors | both | yes, for the factors that are permanent | the value holds only up to shorter differentials | have it |
| L with any factor, any two classes | products by all factors of degree $\leq36$ or $\leq60$ | both | for one class $y$ of degree $\leq60$ and any $x$ | the same, and a term that is not in the table | have it in the engine, rule `product` (§11) |
| tau, H | verdicts, $C\tau$ | differentials of τ-multiples | yes | the target must be killed by τ in Ext, exactly | have it |
| M (cofibres of 2, η, ν) | their Ext, differentials mod τ | $d_r$ on classes killed by $h$ | yes | the lift is known only up to a coset | have it |
| **F** (pairing of the cofibres) | M's input, products | $d_r(ya)$, both factors arbitrary | yes, for 30 factors $y$ | §5 | **new** |
| C (tmf) | published classical data | deaths | yes | it is not our computation | have it, classically |
| mmf | Ext over motivic $A(2)$, the map φ, differentials of mmf | deaths | yes | names of classes under φ | have φ, and tmf as a table (§14); differentials of mmf on τ-torsion classes are not in the engine |
| E, hidden extensions through $C\tau$ | $\pi(C\tau)$ with 2, η, ν | extensions; deaths | yes, to stem 83 | crossing; the target is known up to higher filtration | have it for generators, not for τ-multiples as sources |
| Exactness for τ | $E_\infty$ of $S$ and $C\tau$ | hidden τ extensions, orders | yes, if few classes are open in the stem | one open class spoils the count in its degree | have it (`proofs/tau-extensions.md`), not for orders |
| Transfer of extensions across τ | the last line, extensions | extensions | yes | crossing in both filtrations | have it (`proofs/tau-extensions.md`) |
| Moss convergence | Massey products, differentials | a class detects a bracket | yes for $h$'s, else too many triples | crossing; which α is meant | the hypotheses on differentials are decided by program (§13); `cmot_products` has the Massey products |
| Generalized Leibniz, Mahowald trick | Ext and differentials of several spectra, maps | differentials, extensions | yes, if the spectra are chosen | crossing | not; M and F are special cases without the condition |
| Shuffles | a table of brackets with indeterminacy | relations | no: the search has no natural end | indeterminacy; choice of elements | not |
| Squares | $\mathrm{Sq}^k$ on Ext | differentials | yes | the formula has cases | not; $\mathrm{Sq}^k$ on Ext is missing |

**Cost.** The whole ledger takes about two and a half minutes on one core with rule F, everything read from tables. None of the rules marked "not" needs a longer resolution, except extensions beyond stem 83 (`algnov groups` with more than 64
bits) and mmf beyond stem 96.

**One principle behind all of them.** A wrong step came nearly always from one of three confusions: *unknown* read as *zero*; *zero on $E_r$* read as *zero in Ext*; *an element* read as *its class*. So every table needs a sign for
"unknown", every rule two spaces (what is proved to be hit, what may be hit), and every statement about homotopy must hold for all elements that the class detects.

## 4. The procedure

### Extend the ledger, not a new program

A new design (one general engine for spectra, maps and extensions, as LWX have) would be cleaner, and it is the only way to the two generalized rules in full. But the ledger already is a set of facts that rules enlarge to a fixed
point (`transport` in `cofibre_transport.py` repeats until nothing changes; a rule is an object with one method, `study`), it compares each new rule with about 9,800 known differentials, and rule F needed 220 lines and hardly any change of the
engine. **We propose to extend it**, and to decide on a general engine only when extensions of several spectra are really needed. Three things are missing: premises, extensions as facts, and a report instead of a stop at a contradiction.

### A fact

One line of `facts.csv`:

| Column | Content |
|---|---|
| `id` | number, in the order of proof |
| `kind` | `zero_through` ($d_2,\dots,d_r$ vanish), `differential`, `dies`, `permanent`, `hit`, `extension`, `order` |
| `spectrum`, `stem`, `filtration`, `weight`, `vector` | the class, as a sum in the basis of `cmot` |
| `page`, `value`, `up_to` | the value, and the space up to which it is known |
| `rule` | one name |
| `premises` | the `id`s that were used, all smaller than its own |
| `source` | `published` (with the key of the reference), `computed` (only our programs), `guess` |

- **The proof tree** of a fact is what its premises reach. As a premise always has a smaller number, no argument can go in a circle.
- **Three levels, kept apart.** The level of a fact is the weakest one among its leaves and rules; an unrefereed rule of ours counts as `computed`. A `guess` may be a premise only in a run of its own, whose output says so in every line.
  This replaces the column `rests_on`, which today names every input of the ledger as soon as a rule reads other verdicts.
- **How to get the premises cheaply.** The rules read verdicts through few doors (`Sphere.hidden`, `Products.cycles`, `targets`, `may_be_hit`). Let these doors note what is read while one class is studied. That gives a
  tree that may be too large but never too small, without touching the rules. Later a rule can name its premises itself.
- **Negative premises.** "No shorter differential hits this" is a statement about all sources in a degree. It must be a fact too (`zero_through` for each source), or the tree is not a proof.

### The steps

| | Step | Reads | Writes |
|---|---|---|---|
| 1 | Ext over $\mathbb C$, products, maps to $C\tau$; Ext of the cofibres of 2, η, ν | – | tables of `cmot`, format 2 |
| 2 | Differentials of $C\tau$ and the three cofibres mod τ, and $\pi(C\tau)$ with 2, η, ν | 1 | tables of `algnov`, in the basis of 1 |
| 3 | Turn the tables into facts; check ranges, weights, "unknown" | 1, 2 | `facts.csv`, all `computed` |
| 4 | Fixed point of the cheap rules: B, T, D, K, L, tau, H | facts | more facts |
| 5 | Fixed point with M, P, F; then 4 again | facts, products | more facts |
| 6 | Extensions: through $C\tau$; exactness for τ; transfer across τ; rule E back into 4 | facts, $\pi(C\tau)$ | `extension` facts |
| 7 | Compare, do not correct: every rule on what others have decided | facts | `contradictions.csv`: two facts, both trees |
| 8 | The same from 4 on with published inputs (tmf, orders, brackets) | + published facts | a second file, `published` leaves marked |
| 9 | Per stem: order, number of summands, group if forced | facts | `stems.csv` with ranges |
| 10 | What is open: the pages and targets left, and which single fact would decide the most | facts | `open.csv`, the work list for people |
| 11 | Blind test of the file of 7 and 8 against print, by name and by position | published charts | report; never an input |

A contradiction does not stop step 7 and is not resolved by the program. Both facts and all that rests on them get the mark `disputed`, and a person looks at the smallest common part of the two trees. Until now the program stops at the first one.

The order 4, 5, 6 is only for speed. As mathematics all rules are monotone (more facts never take one back), so the fixed point would not depend on it. The program is not quite: rule H reads "no differential before page $r$" off a class that is still open, and no longer once
the verdict is only "some $d_r$ is not zero". That can lose a conclusion, never give a wrong one.

### What a Lean checker would need

Not the search, only the tree. (a) A structure "multiplicative spectral sequence over $\mathbb F_2$ with a map to, and a boundary from, a second one", with the Leibniz rule and naturality as fields. (b) Each rule as a theorem about this structure;
D, K, L, P, tau and the naturality rules B, T are short, M and F need the pairing of a second and third spectral sequence, H needs the synthetic argument of `proofs/tau-multiples.md` §1 and is the hard one. (c) The tables as hypotheses, or, for
$t\le30$, as the theorems we have (`verified-programs.md`). (d) A checker that goes through the facts in order and does finite linear algebra over $\mathbb F_2$; its soundness is one theorem. The result would read: *if* the tables are right and the
Adams spectral sequence has these properties, *then* this class is a permanent cycle. That the Adams spectral sequence of the sphere exists and converges would still be an assumption. The negative premises make up most of the size.

## 5. Rule F: products in the cofibres of 2, η and ν

*Ours, unrefereed; read a second time by an instance of Claude on 2026-12-26, with the outcome that F1 and F2 hold as stated.* Code: `scripts/stems/duality_transport.py`; tests: `tests/test_duality_transport.py`.

**Why this one.** Of the 129 named permanent cycles that the ledger did not reach or reached only up to a sum, about 50 are products $h_6a$. IWX prove them one by one with $\langle\alpha,2,\theta_5\rangle$, 18 of the 37 rows of their Table 5; rule P cannot
see them, since $h_6$ supports a $d_2$. No other single missing rule covers so many, and the tables were there.

**Setting.** $h\in\{h_0,h_1,h_2\}$ detects $f\in\{2,\eta,\nu\}$, $M$ is the cofibre of $f$, $j:S\to M$ the bottom cell, $q:M\to S^{|f|+1}$ the top cell (with weights $S^{1,0}$, $S^{2,1}$, $S^{4,2}$). The dual of $M$ is a shift of $M$, and the dual of $j$ is $q$.

**Statement.** Let $ha=0$ in Ext, $z\in\mathrm{Ext}(M)$ with $q(z)=a$, and $y$ any class of Ext.

- **F1.** If $j(y)$ and $z$ survive to $E_r(M)$, then $ya$ survives to $E_r(S)$. If both are permanent cycles, so is $ya$.
- **F2.** If moreover $d_r(j(y))=0$, and $d_r(a)=t$, where no differential shorter than $d_r$ hits the degree of $t$, then $d_r(ya)=yt$ on $E_r(S)$. In particular $d_r(ya)=0$ if $d_r(a)=0$, even where $d_r(z)\ne0$.

**Proof.** The evaluation $M\wedge DM\to S$ induces a pairing of Adams spectral sequences $E_r(M)\otimes E_r(M)\to E_r(S)$, up to a shift of degrees, with $d_r\langle u,z\rangle=\langle d_ru,z\rangle+\langle u,d_rz\rangle$. On $E_2$ it is linear over
Ext of the sphere, and $\langle j(y),w\rangle=y\,q(w)$, because $q$ is dual to $j$. So $\langle j(y),z\rangle=ya$, which gives F1. For F2 let $w\in\mathrm{Ext}(M)$ represent $d_r(z)$. Then $q(w)$ represents $d_r(a)$, and as nothing
shorter hits its degree, $q(w)=t$ in Ext. Hence $d_r(ya)=\langle j(y),w\rangle=y\,q(w)=yt$. ∎

*The case $r=2$ is the Leibniz rule:* $d_2(j(y))=0$ means $d_2(y)=hu$, and then $d_2(ya)=hua+y\,d_2(a)=y\,d_2(a)$, as $ha=0$.

There is **no condition on crossing differentials**; it is inside the assumption that $j(y)$ and $z$ survive.

**Where $j(y)$ survives though $y$ does not.** $d_2(h_{j+1})=h_0h_j^2$ is zero in $\mathrm{Ext}(S/2)$. *If $j\ge3$ and $2\theta_j=0$, then $j(h_{j+1})$ is a permanent cycle of $S/2$:* there is $x\in\pi(S/2)$ with $q(x)=\theta_j$. Its filtration is at most 2. It
is not 2, for a class $z$ there would have $q(z)=h_j^2$, so $h_0h_j^2=0$ in Ext, which is false for $j\ge3$. In filtration at most 1 the only class of this stem and weight is $j(h_{j+1})$. ∎ (That $q(z)=h_j^2$ holds in Ext and not only on $E_\infty$: a differential into filtration 2 would start in filtration 0, where this stem is zero.)

With this F1 for $y=h_6$ says: $h_6a$ is a permanent cycle if $h_0a=0$ and *one lift* of $a$ to $S/2$ is permanent. Then an element α of order 2 is detected by $a$; the converse can fail, as the lift of α to $\pi(S/2)$ may have lower filtration. The bracket needs such an α too, and Moss's theorem besides that there
are no crossing differentials.

**How the program knows that $j(y)$ and $z$ survive.** Two modes, and the ledger names them differently.

- `--duality own` (letter F): from the tables of $M/\tau$ alone, as in rule M: the reduction survives, and no class killed by the reduction could be the target.
- `--duality orders` (letter O): besides, for $h_4,h_5,h_6$, the published $2\sigma^2=0$, $2\theta_4=0$, $2\theta_5=0$ (for the last IWX, proof of Lemma 7.24, cite Xu, *The strong Kervaire invariant problem in dimension 62*; the first follows from graded
  commutativity). *$2\theta_4=0$ over $\mathbb C$:* IWX, proof of Theorem 7.1 (p. 66), state that $h_4^2$ is the only element of the $E_\infty$-page of the sphere in stem 30 and weight 16; $2\theta_4$ lies there in filtration at least 3, so it is zero. Isaksen, *Stable stems* (arXiv 1407.8418v2), uses "$2\theta_4$ is zero" in the
  proofs of Lemmas 4.2.19 and 4.2.29 without a reference; the page agrees with his Tables 20 and 21 ($d_3(r)$, $d_3(h_0^3h_5)$, $d_4(\tau^2d_0e_0+h_0^7h_5)$). Independently of this, the classical relations suffice over $\mathbb C$: $\pi_{s,w}(C\tau)=\mathrm{Ext}_{BP_*BP}^{2w-s,2w}$ is zero for $2w<s$ and for $2w=s\ne0$, so $\tau:\pi_{n,w+1}\to\pi_{n,w}$ is an isomorphism for $2w\le n$, $n>0$, and in
  stem $n=2^{j+1}-2$ the group of weight $2^j$, that of $\theta_j$, is the classical one. Verdicts that use this name `orders` among the inputs. The program stops if a table denies one of the three.

Here $y$ or $a$ is one of the 30 factors of the product table; $z$ is taken for every coset of lifts that is possible, and the shortest life counts.

**Result**, classes and τ-multiples to stem 112:

| Ledger | open | stems 1–59 | 60–90 | 91–112 | new permanent cycles | new sources |
|---|---|---|---|---|---|---|
| before | 906 | 9 | 252 | 645 | | |
| F, own tables only | 899 | 9 | 252 | 638 | 1 | 6 |
| F with the three orders | 844 | 7 | 219 | 618 | 55 | 7 |
| without published classical data: before | 1317 | 17 | 379 | 921 | | |
| the same, F with the orders | 1253 | 15 | 347 | 891 | 57 | 7 |

- **Known differentials.** Compared with 9,842 of them (for 92 several values stay possible) and 333,544 pages with $d_r=0$: no disagreement.
- **Blind test** against IWX's charts to stem 90: 469 of 565 named permanent cycles instead of 436, differentials unchanged at 438 of 461; no contradiction. The orders are published theorems and an input; the charts are not.
- **By position:** for 45 of the 55 new permanent cycles nothing is in print as a differential from there, for 10 there are several classes in the degree.
  All seven new sources lie beyond stem 90: five have a $d_r$ of the same length in the charts, two are in stem 112, where the charts say nothing.
- **Against LWX** (classical, to stem 126): 41 new classical permanent cycles; in no bidegree do our permanent cycles and their sources exceed the dimension.
- **Honest limit:** our own tables alone give almost nothing (7 verdicts). They do not show that $j(h_5)$ and $j(h_6)$ are permanent, since some later page always has a possible target. The gain is one published fact, $2\theta_5=0$, used for all products at once.
- **Stems 91 to 112:** 27 verdicts are new, 20 of them permanent cycles. The seven others are sources of a $d_3$, at (92,14), (95,10) and (112,18). None settles one of the open factors 2 in the
  stems 94, 98, 101, 104, 105. One looks like it: a class at (101,7) is now permanent, but it is 101.7.0 $=h_6\cdot$38.6.0, classically $h_1h_6x$, which LWX have as permanent too; their open $x_{101,7}$ is our 101.7.1 (up to the other), still open. No hidden
  extension is added.
- Each condition of the rule has a test that fails when the condition is taken out (nine such changes tried).

## 6. What the rules do not reach

**Missed differentials, 23 of 461, all from stem 61 on** (to stem 59 all 119 are found):

| Reason in print | Number | Sources |
|---|---|---|
| Shuffles and relations in homotopy | 7 | $h_2^2G_0$, $h_4D_2$, $\Delta^2h_1h_3g$, $h_0e_2$, $h_1c_3$, $h_2^2H_1$, $\Delta g_2g$ |
| A $d_2$ from tables or products | 5 | $D_2'$, $\tau Q_3$, $h_0x_{76,6}$, $x_{85,6}$, $h_1x_{85,6}$ |
| A hidden extension in $C\tau$ | 4 | $Ph_2h_6$, $h_0^3x_{78,10}$, $\Delta^3h_1^2h_3$, $h_2^2gH_1$ |
| Products | 3 | $\Delta h_0^2h_3g_2$, $\Delta^3h_1h_3$, $\tau gQ_2$ |
| mmf | 1 | $\Delta^2h_0g^2$ |
| Cited | 1 | $A'$ |
| Only possible, not proved, in print | 2 | $h_1f_2$, $h_1^2f_2$ |

So with a table of all $d_2$, all products, extensions in $C\tau$ and mmf one could hope for 13 more, 451 of the 459 that are settled in print. The other eight are the seven shuffles and the one that is cited: about 2 %.

**Missed permanent cycles, 89** (and 7 whose name is ambiguous): 23 are multiples of $h_6$ where a lift may die late or the annihilator is not $h_0$, 10 belong to $h_5$ and $\theta_5$, 14 are Δ-classes, 42 others. For 35 of the 89 a single page is left. Survival is
seldom proved in print; usually all differentials are known and nothing is left. So most of these follow once the targets are settled, and we cannot say which rule brings how many.

**Missed hidden extensions, 103 of 135** (to stem 80; by 2, η, ν):

| Reason in print | in print | found |
|---|---|---|
| $C\tau$ | 41 | 26 |
| τ | 44 | 3 |
| tmf, mmf | 15 | 0 |
| other (shuffles, multiples, cited) | 35 | 3 |

**What does not become an algorithm.**

- **Choosing the bracket.** A shuffle is easy to check and hard to find: the program would have to try all threefold brackets of known elements, with their indeterminacy, and most relations say $0=0$. A bounded search (entries from a fixed list) is possible; that it ends
  where people look is an accident. 15 of 250 differentials, but 7 of the 23 that are missing here: rare, and exactly at the end.
- **Choosing the spectrum.** LWX get far with many small complexes and maps between them. Which complex sees a given class is guessed by experience; a program can try a list, not invent the list.
- **New input from geometry or from another theory:** $2\theta_5=0$, the Kervaire classes, tmf itself. One such fact can be worth a whole rule, as §5 shows.
- **The elements.** Where a class detects several elements and the statement is false for some, a person changes the element ("replace α by α + β"). This is a finite choice and could be searched, but not in the ledger, which knows classes only.
- **The last ambiguity.** Crossing extensions, and targets "up to higher filtration", need a case-by-case argument near the end of each stem.

An estimate, not a measurement: with the rules of §7, up to 98 % of the differentials to stem 90, and between a half and three quarters of the extensions. Beyond stem 90 it will be less: 618 of the classes to stem 112 are open against 226 to stem 90.

## 7. The next rules, in order

| | Rule | What it could bring, by count to stem 90 | Effort |
|---|---|---|---|
| 1 | *Done:* premises in the ledger, `facts.csv` (§4) | no new verdict; without it nothing further can be trusted or checked | small |
| 2 | *Done, but not for orders of stems:* exactness for τ, then extensions across τ | hoped for up to 41 of the 103 missing to stem 80; it brought 18 | medium; needs stems where little is open |
| 3 | *Done, §11 and §12:* full Leibniz rule for one class of degree at most 60; all classical $d_2$ as a table; products by permanent classes on the cofibres | hoped for up to 8 of 23 differentials; §11 has what it brought | done |
| 4 | Differentials from hidden extensions in $C\tau$, for τ-multiples too | 4 of 23 differentials, 15 of the missing extensions | medium |
| 5 | mmf over $\mathbb C$: *φ and Ext over the motivic $A(2)$ are done, §14* | done by hand for the last differential (§14); the engine lacks the product by $g$ on mmf and the extensions of tmf | medium |
| 6 | Generalized Leibniz rule with the test for crossings; Moss's theorem: *the test of its hypotheses is built, §13* | brackets as facts, the basis for shuffles | large: here a general engine pays |

One small improvement of rule F is left: a lift that may die on a class that is already hit in the sphere need not count.

## 8. The question for Konrad, answered

Shall the ledger be extended as in §4, premises first (row 1, then row 2 of §7), or shall a general engine for several spectra be planned at once? We proposed the first. Konrad, 2026-12-24: "1 now, plan 2 for later". The plan is `several-spectra-plan.md`.

## 9. Limits of this note

- The counts of §2 rest on our reading of the proofs in IWX; another reader would move some rows. We did not check the proofs.
- Known from memory only: the machine computation of all classical $d_2$; that the pairing of Adams spectral sequences used in §5 is standard for finite spectra.
- The table of names comes from $C\tau$, so a name holds up to τ-multiples; 90 of the 438 differentials have a target without a name there and were compared by source only.
- Extensions are measured to stem 80, because the groups of $C\tau$ end at stem 83.

## 10. To repeat it

The ledger; the engine with the rule of §11 is at the end of §11.

```bash
# the ledger with rule F: the options of proofs/tau-multiples.md and proofs/hidden-extensions.md, and
uv run python scripts/stems/complex_transport.py ... --complexes DIR --products DIR --duality orders --out DIR     # about two and a half minutes
uv run python scripts/stems/cofibre_blind_test.py --cofibre DIR --reference DIR --ledger LEDGER.csv
uv run pytest tests/test_duality_transport.py
```

## 11. The full Leibniz rule

*Built 2026-12-27: the rule `product` in `scripts/stems/spectra_engine.py`, option `--product T` of `spectra_tables.py`; tests in `tests/test_spectra_engine.py`. That the Adams spectral sequence is multiplicative is standard; the way it is read here is ours and nobody has refereed it. The counts were only computed.*

**Statement.** Let $y,x\in E_2$ of the sphere over $\mathbb C$ both survive to $E_r$, let $u$ represent $d_r(y)$ and $v$ represent $d_r(x)$. Then $yx$ survives to $E_r$, and $ux+yv$ represents $d_r(yx)$. The representatives of $d_r(yx)$ are the coset of $B_r$ that contains it,
$B_r$ being what differentials shorter than $d_r$ hit.

*Proof.* $E_r$ is an algebra, $d_r$ is a derivation, and the products on $E_r$ come from those of Ext. ∎

**How it is read.** $C_r(\cdot)$ is the set of the engine that contains all representatives, "high" a set that contains $B_r$.

1. *Forwards.* $yx$ survives to the smaller of the two pages, and $C_r(yx)\subseteq C_r(y)\,x+y\,C_r(x)+\text{high}$.
2. *Backwards.* If $x$ survives to $E_r$, then $yv\in C_r(yx)+ux$ for the true $v$ and every representative $u$. A $v$ for which no $u\in C_r(y)$ satisfies this is struck out. If none is left, $x$ is gone before $E_r$.
3. *The product is zero in Ext.* Then $ux+yv\in B_r$: a relation for $v$, and, if there is one value, a class that is hit by a shorter differential.

**Conditions.**

- **Page.** Nothing is said beyond the page to which both survive. So an $h_4$, $e_0$, $i$, … with $d_2\neq0$ gives a $d_2$ only, however $yx$ goes on.
- **Therefore not the 13 factors alone.** Of the 13 that rule P does not use, 11 support a $d_2$, one a $d_3$ ($\Delta h_2^2$), and $d_1$ is by now known to be a permanent cycle. What reaches further are *products* of factors that live longer: $h_0h_4$ and $h_0^3h_5$ ($d_3$), $h_3h_5$ ($d_4$), or such as $h_1h_4$, which are permanent though no product of permanent factors.
  The program takes as $y$ any sum of products of factors and τ of degree at most $T$ that lives to $E_3$, except those that are sums of products of others that live as long (they say nothing new). If $y$ turns out to be permanent it is used as a map, like the factors of rule P.
- **τ-multiples.** $\tau^ky$ is a class of its own, with its own page: $d_2(e_0g)\neq0$, and $\tau e_0g$ lives to $E_3$. That is one of the $y$ used most. Nothing is divided by τ.
- **Weights.** Every class sits in one weight, products add them, and a value is looked for in one weight only. So a τ-torsion class is a possible value like any other.
- **Crossing.** There is no condition, as $y$, $x$ and $yx$ are compared on one page. The price: when $ux+yv$ may be zero on $E_r$, nothing follows for longer differentials.
- **Unknown is not zero.** $ux$ needs the product by $u$, which is no factor. The program writes $u$ as a sum of words in the factors. If there is none, or a product on the way lies outside the table, nothing is concluded.

**Products.** Two tables of `cmot_tables`: to stem + filtration 232 with the 30 factors of degree at most 36, and to 170 with the 78 of degree at most 60 (option `--more-products`). Every class of Ext to degree 60 is a sum of words in the second set. Different words for one class give the same product: 7,213 random cases with a product that is not zero, no exception.
Of the 48 new factors the permanent ones are used as in rule P too, for instance $Mh_1$, $\Delta h_1d_0$, $\tau g^2$, $h_2g^2$.

**What it gives.** The engine to stem 96 *without classical data*, basis elements in all studied weights:

| | open, stems 0 to 90 | open, 91 to 96 | rank of the forced deaths, of 2,047 in print | named differentials not found, of 461 |
|---|---|---|---|---|
| before | 442 | 287 | 1,906 | 27 |
| the rule, 30 factors | 434 | 259 | 1,911 | 26 |
| 78 factors, without the rule | 268 | 210 | 1,949 | 19 |
| the rule, 78 factors | **189** | **117** | **1,964** | **16** |
| *for comparison: before, with the classical data* | 217 | 125 | 1,961 | 17 |

- **Blind test**, charts of Isaksen–Wang–Xu to stem 90, no input: 4,971 degrees compared page by page, **no violation** in any run. No verdict of the engine or of the old ledger is lost, and there is no contradiction inside the engine.
- **Lin–Wang–Xu**, classical, no input: all 1,363 bidegrees of the stems 1 to 96, page by page, no violation.
- **Of the 23 differentials of §6** 5 are found now: $h_2^2G_0$, $\Delta^2h_1h_3g$, $\Delta^3h_1h_3$, $\tau gQ_2$ and $\tau Q_3$. The first four the engine had before, though only with classical data for some; **only $\tau Q_3$ is new**. The other 18 stay, two of them ($D_2'$, $h_0x_{76,6}$) because a name in print is a sum for us.
  The hope for 8 was too high: most of the others wait for one fact from a shuffle or from elsewhere, for instance $\Delta h_0^2h_3g_2$ for $d_5(A')$, which IWX cite.
- **The real gain is another one:** our own tables now reach what needed the published classical data before.
- **Classically**, beyond what Lin, Wang and Xu have, two classes of stem 95 are permanent: one in (95,5), one in (95,9). These are $h_2g_3$ and $h_1x_{94,8}$, which `proofs/stem-bounds.md` §6 gives by other arguments. So this confirms them and is no new value.
- **To stem 112**, without classical data: 721 basis elements in all weights are open, before it was 1,761 (the rule with 30 factors: 1,669). Of the 906 that the old ledger left open *with* classical data, the engine decided 390 before and decides 652 now; 254 stay, 183 of them in the stems 91 to 112.
  The blind test to stem 90 passes again (1,966 deaths, 16 named differentials not found), and so does the comparison with Lin–Wang–Xu in 1,917 bidegrees to stem 112. *Not blind-tested over ℂ:* the τ-multiples and torsion classes beyond stem 90, as nothing in print has them.
- **No group changes**, and no bound that we know of (`ext_pages.py` was not run with the new ledger). Beyond stem 90 everything classical that is new here is in the data of Lin, Wang and Xu already, but for the two classes in stem 95. The open factors 2 in the stems 104 and 123 are not touched.
- **Replay:** all 1,099,794 facts of the run to stem 96 with 78 factors follow from their premises alone, and all 1,069,874 of the run with 30. The runs to stem 112 were not replayed.
- **Mutations:** of 20 changes to the rule that take a condition out, the tests find 17; the other three change no result.

**Not done.** The Leibniz rule on the cofibres of 2, η, ν for a $y$ that is not permanent ($d_r(ym)=d_r(y)m+y\,d_r(m)$; for permanent $y$ see §12); pairs in which both classes have degree above 60. A run to stem 112 with the classical data. The proof trees were not read one by one, and no second reader has seen the rule.

```bash
uv run python scripts/stems/spectra_tables.py --tables DIR --cofibre DIR --complexes DIR --products DIR --more-products DIR --product 60 --duality orders --groups FILE --groups-cofibre DIR --max-stem 96 --out OUT     # 9 minutes, 4.7 GB; to stem 112 37 minutes, 7.9 GB
```

## 12. The classical $d_2$ as a table, and products on the cofibres

*Built 2026-12-28. Neither uses the rule of §11. The arguments are ours and nobody has refereed them; the counts were only computed.*

### The classical $d_2$

`scripts/tables/ext_d2_classical.py` writes the published $d_2$ (Beauvais-Feisthauer, Chatham, Chua, Zenodo 8021736) in our basis. Their basis is another one, and nothing says which class is which. The program does not guess:

1. At $\tau=1$ the comparison of the two copies of Ext is a ring isomorphism $\varphi$. For each factor $f$ of our table that is alone in its bidegree, $\varphi(f)$ is the one nonzero class there. So $\varphi(1)=1$ and $\varphi(fx)=\varphi(f)\varphi(x)$ for all $x$. These are linear equations over $\mathbb F_2$ for the matrices of $\varphi$, all bidegrees together.
2. For a class $x$ of ours the table lists $\varphi^{-1}d_2\varphi(x)$ for *every* solution $\varphi$ that is invertible in the two bidegrees. The true value is on the list. One entry means that it is known.

So no differential of ours and no name of a class enters. To stem 90 all 899 classes have one value, 296 of them not zero; to stem 113 it is 1,846 of 1,854 (633 not zero), and the other eight have two or three. The tables of products with 30 factors and with 78 give the same file to stem 90.

`spectra_tables.py --classical-d2 FILE` reads it, in the least weight of each stem only, where τ is an isomorphism on Ext in the stem and beside it. The facts it gives rest on the input `d2`.

**Against the engine**, which found its $d_2$ without this table (run to stem 112 with 30 factors and without the rule of §11): 2,531 vectors agree, **none disagrees**. 137 vectors were open on $E_2$ in the engine; the table decides 123. To stem 62 the engine had every $d_2$ already, and the table changes nothing there.

### Products on the cofibres

Let $M$ be the cofibre of 2, η or ν and $y\in\pi_{**}$ on a class of a factor. Then $y$ acts on $M$, and the map $M\to M$ gives on Ext the product by the class. Option `--modules`: the engine gets τ and every factor as a map of $M$, and the rules *pull* and *push* read it as they read the factors on the sphere. If it is open whether the factor is permanent, the map says nothing.

- On the bottom cell $y\cdot j(a)=j(ya)$.
- A lift of $e$ goes to a lift of $ye$. No table has Ext of $M$ as a module, so it is known up to $j(\mathrm{Ext}(S))$ only. The engine carries this set along: it concludes for a class on a lift only what holds for every value in the set.

### What they give

The engine to stem 96 without the rule of §11, with 30 factors, basis elements in all studied weights:

| | open, stems 0 to 90 | open, 91 to 96 | rank of the forced deaths, of 2,041 in print |
|---|---|---|---|
| before | 442 | 287 | 1,906 |
| products on the cofibres | 410 | 265 | 1,908 |
| and the classical $d_2$ | **159** | **130** | **1,973** |
| *for comparison: the rule of §11, 78 factors* | 189 | 117 | 1,964 |

- **The table of $d_2$ does most of it.** It is applied in one weight of each stem; τ, the cofibres and the products carry it to the others. It is an input from print, so the last row but one no longer shows what our own tables reach alone.
- **Blind test**, charts of Isaksen–Wang–Xu to stem 90: 4,971 degrees page by page, no violation. **Lin–Wang–Xu**, classical: 1,333 bidegrees of the stems 1 to 95 of the sphere, no violation. For the cofibres of 2, η and ν themselves, which the test above does not see: 4,563 bidegrees to stem 95, no violation.
  (The authors of the charts took some of their $d_2$ from work by Chua, who is also an author of the table. So for the row with the table the $d_2$ are not blind.)
- **Replay:** all 1,104,184 facts of the run with the products follow from their premises alone, and all 1,135,465 of the run with both.
- **The reading of the charts was wrong in one place.** Their last file has the page $E_6$ and every longer differential, and `p` marks one that is only possible. The test took all of these for certain $d_6$, so it reported a violation at $h_1^2f_2$ (86,6,46), for which the paper leaves a $d_{10}$ open, as the engine does.
  The program now takes the length from the filtrations and counts `p` as possible only (`tests/test_vector_verdicts.py`). The rank in print is therefore 2,041 and not 2,047 as in §11. The runs of §11 to the stems 96 and 112 were tested again: no violation.
- **A bound without the rule of §11:** with these verdicts `ext_pages.py` gives at most $2^{16}$ in stem 95, which is our order; see `proofs/stem-bounds.md` §7.
- **No group changes.**

```bash
uv run python scripts/tables/ext_d2_classical.py --reference DIR --products DIR --last 113 --out D2.csv     # 20 seconds
uv run python scripts/stems/spectra_tables.py ... --modules --classical-d2 D2.csv --max-stem 96 --out OUT     # 21 minutes, 5.1 GB
```

## 13. The hypotheses of Moss's theorem

*Built 2026-12-28: `scripts/stems/moss.py`, `scripts/stems/moss_blind_test.py`, `tests/test_moss.py`. The theorem is Moss's; that the program reads it rightly is ours and nobody has refereed it. The counts were only computed. The full Leibniz rule (§11) is not used:
the program stops if the file of facts has one by it.*

**The theorem.** R. M. F. Moss, *Secondary compositions and the Adams spectral sequence*, Math. Z. 115 (1970), Theorem 1.2 with (1.3), p. 285, read in the original. Over $\mathbb C$: Belmont and Kong, arXiv 2112.08689v2, Theorem 1.1 with Definition 2.4, for all spectral
sequences of this kind. Let $a,b,c$ be permanent cycles that detect α, β, γ, with

1. $ab=0=bc$ on $E_r$,
2. $\alpha\beta=0=\beta\gamma$ in homotopy,
3. for $(s,f,w)$ the degree of $ab$, and the same for $bc$: for all $0\le f'\le f-r$ every element of $E_{f-f'+1}$ in stem $s+1$, filtration $f'$ and weight $w$ is a permanent cycle.

Then $\langle a,b,c\rangle$ on $E_r$ contains a permanent cycle that detects an element of $\langle\alpha,\beta,\gamma\rangle$. Condition 3 is "no crossing differentials". It is the same as Definition 2.14 of IWX: a $d_t(x)$ from filtration $f'$ that ends above $f$ has
$t\ge f-f'+1$, and "above $f$, below $f+n+1$" for a $d_{r+n}$ says $f'\le f-r$.

**What the program decides.** That $a,b,c$ are permanent cycles, (1) and (3), from the facts of the engine, for every vector of a degree and not only a basis.

- *holds*: each condition is proved. *fails*: one of them is proved to be false. *open*: neither, with what is missing.
- An unknown product, a degree beyond the tables, a stem that was not studied, a differential that is only possible: each gives *open*.
- A later page has weaker conditions, but its Massey product is another one and often says only "0 or higher filtration". So the program answers page by page, and as one answer it gives that of the first page on which both products are zero.

**What it does not see.** That $\alpha\beta=0=\beta\gamma$, checked separately (below); which α is meant, if $a$ detects several. The Massey product is computed separately, see below. *So "holds" is no statement about a Toda bracket.*

### Blind test

Engine to stem 96 with products on the cofibres and the classical $d_2$ (last run of §12). Neither the brackets nor the charts are an input, but the table of $d_2$ and the charts share an author.

**The crossing condition by itself**, in every degree to stem 89 and on every page, against the charts of IWX (252,629 cases):

| in print | here: holds | fails | open |
|---|---|---|---|
| no crossing | 215,694 | 0 | 3,055 |
| a crossing | 0 | 716 | 301 |
| the charts do not say | 32,732 | 3 | 128 |

No disagreement. The run with our own tables and 78 factors, without the $d_2$, has none either (213,911 and 700 decided).

*On 2026-12-29 two entries of this table were corrected: in (57, 30) and (83, 44) the program had been given a class that is zero in Ext or lies in the wrong degree, so two "holds" were statements about nothing. The program now refuses an entry that is zero.*

**Table 10 of IWX.** 51 rows of threefold brackets have a Massey product or one differential as their proof, which means Moss's theorem (IWX, proof of Theorem 6.3). On the page that they use:

| | rows | |
|---|---|---|
| holds | 26 | |
| holds if $\theta_5$ exists | 16 | the rows $\langle\alpha,2,\theta_5\rangle$. That $h_5^2$ is permanent is a published theorem, which the engine does not have |
| open | 7 | $d_5(A')$ is missing for three (IWX cite it), $d_6(h_2^2H_1)$ and $d_3(M\Delta^2h_1)$ for one each; in (57, 30) $ab=0$ on $E_6$ is open, and in (83, 44) $\langle\tau h_1Q_3,h_0,h_3^2\rangle$ a crossing from (69, 4, 36) is possible |
| **fails** | 2 | see below |

**Other places.** Print and program agree on Moss's Example (i) (*holds*) and Example (ii) (*fails*), IWX Example 2.23 (*holds* on $E_4$) and 2.24 (*fails*), and Lemma 7.83 (*holds*; there the lemma concludes that $\eta\alpha\ne0$). For $\langle\kappa,2,\theta_5\rangle$ the program says *fails* on $E_3$, because
$h_0d_0\neq0$ there, and *holds* on $E_4$ with $\theta_5$; that is why IWX need Lemma 6.24 for it. *Open*: Lemmas 5.42, 7.92, 5.38, 5.64 and 5.78, in the last three because it is open here that $a$ supports a differential, which is what these lemmas prove.
For Lemma 5.78 the crossing condition, which its proof does not discuss (`proofs/stems-push.md`), fails only if a $d_{10}$ or $d_{13}$
leaves $\tau^3g_2^2$, $\tau h_1x_{87,7}$ or their sum in (88, 8, 45), or a $d_{12}$ leaves $\tau^3h_0g_2^2$ in (88, 9, 45); the engine does not exclude them, the charts of IWX show none there. Lemma 5.57 is the last row of Table 10. Lemma 5.69 uses a row that holds and brackets that Moss's theorem does not give; Remark 5.82 has no bracket.

**Two rows of Table 10 where a differential crosses.** Their proof is a Massey product on $E_2$, and on $E_2$ condition 3 is false, by differentials that are in IWX themselves:

- (75, 42), $\langle\Delta h_0^2d_0e_0,h_1,h_1^3h_4\rangle$. The product $h_1\cdot\Delta h_0^2d_0e_0$ lies in (56, 15, 31), and $d_4(\tau^3e_0g^2)=\tau d_0^4$ goes from (57, 12, 31) to filtration 16. *Used in* Lemma 5.45, $d_4(\Delta^2h_1h_3g)$. The engine finds a $d_4$ on this class without the bracket.
- (82, 45), $\langle\Delta e_1+C_0,h_1^3,h_1h_4\rangle$. The product by $h_1^3$ lies in (65, 11, 36), and $h_2C'$ in (66, 8, 36) supports a $d_4$ to filtration 12 (IWX: $d_4(C')=Mh_2d_0$). *Used in* Lemma 7.127, a hidden ν extension. For another proof see below.

This does not say that the two brackets are wrong, only that Theorem 2.16 does not give them as it is stated.

### A second reader for the two rows

*2026-12-28. A fresh instance of Claude (claude-opus-5-6) got the sources and the question, with two rows that hold as controls, and was not told our verdict or that there is one. Neither reading is refereed.*

**Its verdict**, in its words: "(75,42), $E_2$: hypotheses fail (also on $E_3$); on $E_4$ they hold, but do not give the printed statement", the same for (82,45), and "'Fail' means the cited theorem does not apply. I have not shown that either bracket is false."
The controls (32,17) and (72,38): "hypotheses hold". It finds that Moss's (1.3), Definition 2.14 of IWX and Definition 2.4 of Belmont and Kong name the same degrees, tests them on IWX's Examples 2.23 and 2.24, and finds the two crossings that §13 has: $d_4(\tau^3e_0g^2)=\tau d_0^4$, which is τ times a row of Table 7, and
$d_4(h_2C')=Mh_0^2g$, which is $h_2$ times one.

It adds: on $E_4$ the Massey products lie in filtration 16 and 10, where there is nothing, so Moss's theorem gives only that the Toda bracket contains an element of filtration at least 17 or 11, "0 or a class detected by" the printed one. No lemma or remark of the paper treats the two rows apart. We read Table 10 (p. 118), Table 7 (p. 113) and Definition 2.14 (p. 18) once more on the page.

**Versions.** Read: arXiv v3 (19 January 2023), the last one on the arXiv. We have neither v1 and v2 nor the published text (Publ. Math. IHÉS 137, 2023, accepted in April 2023), which could not be read as a web page. So we do not know whether the two rows changed there. The page of the journal shows no erratum.

**(75, 42): the differential holds without the bracket.** Lemma 5.45 needs it only to see that $\tau\Delta h_2^2d_0^2e_0$ is hit. The engine finds $d_4(\Delta^2h_1h_3g)=\tau\Delta h_2^2d_0^2e_0$ in the names of IWX's charts. In the run with our own tables (`a96`) the fact has 187 facts behind it. The value comes from $C\tau$, by the projection to the top cell from (77, 13, 40);
the rest are products, the cofibres of 2 and η, and degrees where nothing can be hit. No Toda bracket, no published differential and no use of the full Leibniz rule is among them. No fact lies in the degree of the bracket. The classical table of Lin, Wang and Xu has a $d_4$ there too. The bracket itself stays without a proof here.

**(82, 45): a possible proof, with one step open.** Let α be detected by $\Delta e_1+C_0$, and choose $\eta_4$ with $\eta^3\eta_4=0$. *Ours, not refereed.*

1. Moss's theorem does apply to $\langle\nu\alpha,\eta^3,\eta_4\rangle$ on $E_2$: for $\langle\tau Mh_0g,h_1^3,h_1h_4\rangle$ the program says *holds* in both runs. The Massey product is $\tau Mh_0g^2$ (IWX, proof of Lemma 7.127), without indeterminacy, as Ext is zero in (20, 4, 12) and (69, 13, 38). So the bracket contains some δ detected by $\tau Mh_0g^2$.
2. On $E_4$ the theorem applies to $\langle\alpha,\eta^3,\eta_4\rangle$ and gives an element β of filtration at least 11. There only $(\Delta e_1+C_0)g$ survives in (82, ·, 45), by the charts.
3. $\nu\beta$ lies in $\langle\nu\alpha,\eta^3,\eta_4\rangle$, up to sign. So $\nu\beta$ is δ up to $\nu\alpha\cdot\pi_{20,12}$, which has filtration at least 16, and $\pi_{69,38}\cdot\eta_4$.
4. If $\pi_{69,38}\cdot\eta_4$ has no element detected by $\tau Mh_0g^2$, then $\nu\beta\neq0$, so $\beta\neq0$, and *both* the row and Lemma 7.127 follow. In $\pi_{69,38}$ there are two classes: $h_1^6h_6$ detects $\eta^5\eta_6$, and $\eta^5\eta_6\eta_4=0$. **Open is an element detected by $h_0h_2G_0$, times $\eta_4$.** IWX say "by inspection of indeterminacies" at this place.

Other ways do not decide it. In the cofibre of ν the extension cannot be seen, because $\tau Mh_0g^2=h_2\cdot\tau Me_0g$ is zero there already in Ext. Classically neither class is left, as both are killed by $\tau^2$ on $E_\infty$, so the tables of Lin, Wang and Xu say nothing. Our groups of $C\tau$ with their products end at stem 83.

**In the atlas** nothing rests on the two rows: no entry, note or generator cites them or Lemma 7.127. The groups in the stems 75 and 76 depend on the $d_4$ of Lemma 5.45, for which see above. A draft for Corrections is `isaksen_wang_xu_2023_table_10_crossing` in `data/atlas.yaml`.

### Counts

All $\langle a,b,c\rangle$ with $a,c$ among the 44 factors that are permanent cycles, $b$ a generator that is one, and both products zero or hit, to stem 96, on the first page where both products are zero:

| | triples | holds | fails | open |
|---|---|---|---|---|
| with the classical $d_2$ | 1,425,878 | 1,305,381 | 91,638 | 28,859 |
| own tables, 78 factors | 1,425,059 | 1,297,172 | 91,170 | 36,717 |

Every *fails* and every *open* is a crossing, by the way the triples are chosen. Most triples are of no interest: the Massey product is zero or decomposable. The number says only that the condition is rarely the obstacle: it is false for 6 %, and unknown for 2 %.

**Tests.** 22 on made-up spectral sequences. Of 26 changes to the program that shift a bound or drop a condition they find 24; the other two change nothing, as the engine makes the same check again.

### The Massey products

*Built 2026-12-29: `scripts/stems/massey.py`, `scripts/tables/massey.cpp`, `scripts/stems/massey_brackets.py`, `tests/test_massey.py`. Computed, not refereed.*

From the stored resolution of `cmot`, over $\mathbb C$. A product $\langle a,b,c\rangle$ on $E_2$ comes from a homotopy, with the indeterminacy $a\cdot\mathrm{Ext}+\mathrm{Ext}\cdot c$; a fourfold product from all defining systems, so that its set of values is computed and not assumed. On $E_r$, $r\ge3$,
it is $uc+av$ with $d_{r-1}u=ab$ and $d_{r-1}v=bc$; the differentials are a short list in the program, taken from print, and only for these pages does it use any input from the literature. The indeterminacy takes the cycles and boundaries from the facts of the engine.

*Checks.* 3,000 random products agree with the tables of `cmot` (1,626 nonzero). Known products and fourfold products come out; $\langle h_1,h_1,h_1\rangle$, $\langle h_1,h_0,h_3^2\rangle$ on $E_2$ and $\langle h_1,h_0,h_1,h_0\rangle$ are refused, and wrong values are reported as *differs*.

**Table 10 of IWX**, with 56 rows entered: 48 agree; 4 more agree only because the printed element lies in the indeterminacy; 1, (70, 37), agrees only up to the choice of basis behind the printed name (the difference is $\tau MPe_0$); 3 cannot be decided, namely (20, 11) and two other fourfold products on a later page. None contradicts print.

**The brackets of the atlas** (`--atlas`): of the 2-primary ones whose entries are classes of Ext, 18 agree. They include $\langle\theta_4,2,\kappa\rangle$ on $E_4$, where $u=0$ and $d_3(h_0h_4)=h_0d_0$ give $h_0h_4^3$, and $\langle\nu\theta_4,\nu,\sigma\rangle$ with $\nu\theta_4$ entered as $p$. *Cannot decide*, 8:
$\langle2,\theta_4,2\rangle$ and $\langle\nu,\eta,\eta\theta_4\rangle$ (the product is zero and the atlas's class is in another filtration), $\langle\bar\kappa,t,\eta\rangle$ (no listed $d_3$ hits $ab$), the two fourfold products on later pages, $\langle\theta_5,2,\{X_2+C'\}\rangle$ (stem 126), the bracket over a general field and the odd primary ones.
A product that agrees says that the algebra is consistent with the entry of the atlas; it does not prove the statement about homotopy.

**The two rows where a differential crosses.** The Massey products are what IWX print: $d_0jm$ in (75, 42) and the class at (82, 12, 45), which is $(\Delta e_1+C_0)g$. The check changes nothing: the algebra is right and the hypothesis of Moss's theorem still fails.

**Fourfold brackets and Moss.** *No source that we read states a $\mathbb C$-motivic version.* IWX (Remark 2.25) say that one exists. For the classical Adams spectral sequence there is S. O. Kochman, *Stable homotopy groups of spheres*, LNM 1423 (1990), Theorem 4.2.3(b), pp. 76–77, read in the original.
Its hypotheses are stronger than "no crossing": for the two threefold subbrackets the whole group $E_{N+r}^{p,q+N}$ must vanish, $N\ge1$. The program checks its (i) and (ii), not that the fourfold bracket is defined. For $\langle h_1^2,h_2,h_1,h_0\rangle$, $\langle h_1,h_3^2,h_1,h_3^2\rangle$ and $\langle h_1^2,h_4^2,h_1^2,h_4^2\rangle$
(i) is false, so the theorem does not give them; their Massey products agree with print.

### Condition 2, from hidden extensions

*Built 2026-12-29: `scripts/stems/moss_extensions.py`, `tests/test_moss_extensions.py`. Computed, not refereed.*

The condition is (2) above: Moss 1970, Theorem 1.2; IWX Theorem 2.16 (2); Belmont–Kong Theorem 1.1. It asks for **one** choice of α, β, γ with both products zero (IWX, Remark 2.17). Since $ab=0$ (condition 1), $\alpha\beta$ lies above the filtration of $ab$. A pair is settled by one of:

- **room**: $E_\infty$ is zero above that filtration in the stem and weight of $\alpha\beta$, from the engine's facts.
- **lift**: one entry is $2$, $\eta$, $\nu$ or $\tau$ and a lift of the other to the top cell of the cofibre is a permanent cycle. Then some α has $h\alpha=0$.
- **local**: everything left above is $P^kh_1^m$ or $P^kh_1^mc_0$, and α or β can be chosen to vanish after inverting η. Uses Andrews–Miller (arXiv 1710.08018v1, §1.1: $\eta^{-1}\pi_{*,*}=\mathbb F_2[\eta^{\pm1},\sigma,\mu_9]/(\sigma^2)$, nothing in coweights 1 and 2 mod 4) and Guillou–Isaksen (arXiv 1501.02872v1, Theorem 1.1).
- **factor**: $x=gx'$ with $x'$ permanent and $(x',y)$ settled.
- **chart** (a marked input, only with `--reference`): the classical chart of IWX has no hidden extension by that $h$ on $x$, and their Tables 17, 20, 23 list no possible one. Over $\mathbb C$ it also needs that no class above $\alpha\beta$ is τ-torsion in its weight, and that every class above $a$ exists in the weight of $a$.

*Fails* comes only from a hidden extension on the chart whose target exists in the weight of the product.

**Blind test** (`--blind`): against the hidden extensions on the chart by 2, η, ν, the computed rules prove 0 of 35 products zero. 10 more say nothing over $\mathbb C$ (the target has a smaller weight), for 40 the class is not found here as a permanent cycle. The first run found 15 false proofs: two rules did not ask that $ab$ be zero in $E_\infty$. The chart rule has no independent test.

**Result**, over the threefold brackets of Table 10, of §13 and of the atlas (76):

| | |
|---|---|
| holds | 55 |
| open | 20 |
| fails | 1: $\langle e_0A',h_1,h_2\rangle$, which IWX Lemma 7.83 assumes in order to prove that $\eta\alpha\ne0$. As expected |

**No value of the atlas was found to rest on an unmet condition.** Its two own conclusions by Moss hold: $\langle\theta_4,2,\{n\}\rangle$ (stem 62) has all of 1–3, and $\langle16\rho_{15},2,\theta_5\rangle$ (note of the stems 77, 78) lacks only that $h_5^2$ is permanent, which is published.

**Not covered** (condition 2 open):

| brackets | what is not shown to vanish |
|---|---|
| $\langle\bar\kappa,t,\eta\rangle$ (atlas), $\langle\nu\theta_4,\nu,\sigma\rangle$ (atlas) | both pairs of the first, $\nu\theta_4\cdot\nu$ of the second |
| (15, 8), (18, 10) | $\sigma$ times $8\sigma$, $2\sigma$: κ lies above |
| (16, 9) $\langle\eta,\sigma^2,2\rangle$ | each pair for some σ², not shown for the same one |
| (57, 30), (79, 42), (83, 44), (82, 45), (87, 47), (72, 38) | $ab$ |
| (64, 34), (68, 36), (71, 39), (93, 50), (95, 50) | $bc$ |
| Lemmas 5.38, 5.64, 5.78, 7.92 | one pair each |

That σ·8σ and σ·2σ vanish is classical (Toda); the program has no rule for such relations.

**Not done.** Relations in homotopy from print (Toda's, IWX Tables 16, 19, 22 beyond the chart); fourfold brackets; a fourfold product on $E_r$ with $r\ge3$; stems beyond 95 for Moss's hypotheses.

```bash
uv run python scripts/stems/moss.py --tables DIR --cofibre DIR --products DIR --more-products DIR --max-stem 96 --facts OUT/facts.csv --triple "h3 * h3, h0, h1"     # 6 seconds; --count: one minute
uv run python scripts/stems/moss_blind_test.py (the same) --reference DIR     # 35 seconds
uv run python scripts/stems/moss_extensions.py (the same, with --complexes DIR --facts OUT/facts.csv.gz) --reference DIR     # 15 seconds; --blind: the test
uv run python scripts/stems/massey_brackets.py RESOLUTION --factors DIR/factors.csv (the same) --facts OUT/facts.csv.gz     # 30 seconds; --atlas for the atlas's
```

## 14. mmf over ℂ: Ext over $A(2)$ and the map from the sphere

*What this section says is computed by us, unless a line names a source. The arguments are not refereed.*

**The answer.** Isaksen, Wang and Xu give tmf or mmf as a reason in 90 rows of their Tables 4 to 8, 14, 15, 18 and 21: 74 rows on differentials and 16 on hidden extensions. With Ext over the motivic $A(2)$, our map φ from Ext of the sphere, and the published differentials of tmf as an input,
the engine finds 73 of the 74 on the page in print. For 13 of the 16 hidden extensions φ shows source and target, and nothing else can be the target, so the extension follows from the one in tmf, which is not among our data.

**Ext over $A(2)$.** `ext_motivic.py` stopped at $t=140$ for a small reason: its table of exponents ended at $\xi_6$, and $\xi_7$ begins in degree 127. It now goes on; to $t=140$ there are 15,583 classes, 4,500 of them τ-free, in a minute and a half. Three comparisons:

- *with ℝ:* multiplication by ρ gives a long exact sequence of Ext over ℝ and ℂ, so the generators over $\mathbb F_2[\rho]$ of `motivic-r-A2-2` predict every dimension over ℂ. They agree in all 6,533 degrees to stem + filtration 56, where that table is complete;
- *with tmf:* the ring in the data set of Lin, Wang and Xu (13 generators, 72 relations) maps to ours at τ = 1. All 72 relations hold and the monomials give a basis in all 2,490 degrees to stem 96. The images of the generators are forced: only in the degree of $\delta$ are there two classes, and the second violates $h_0^2\delta=0$;
- *with Isaksen's ring:* $d^2=Pg+h_1^3\cdot\Delta h_1$ (arXiv 0903.5217v1, p. 16), with the term that τ kills.

**The map φ.** `unit_map_mmf.cpp` lifts the identity of $\mathbb F_2[\tau]$ to a chain map from the resolution over $A(2)$ into the one over $A$, which `cmot` has stored. No name and no choice enters. The program stops if a lift does not exist or needs a negative power of τ; neither happens. To stem 96 and $t=140$ φ is known on 9,854 classes, and 8,329 of
them do not go to zero. $\varphi(h_ix)=h_i\varphi(x)$ holds for $i=0,1,2$, in 8,403 cases with a value that is not zero. The same program lifts the generators of Ext over $A(2)$ and gives the products with them.

**In the engine** mmf is one more spectrum (`scripts/stems/mmf.py`, `spectra_tables.py --mmf DIR [--tmf DIR]`) with the map `unit` from the sphere, products by τ, $h_0,h_1,h_2,c_0,d_0$, and the map `invert tau` to tmf, a table that is the same in all weights. All of them are maps of spectral sequences, so no rule is new. The ledger marks what rests
on φ with the input `mmf` and what rests on the published tmf with `tmf`. Without `--tmf` nothing published enters.

| Rows of IWX by reason | in print | found without mmf | with φ alone | with φ and tmf |
|---|---|---|---|---|
| $d_2$, tmf | 20 | 9 | 9 | 20 |
| $d_2$, mmf | 1 | 1 | 1 | 1 |
| $d_3$, tmf | 9 | 4 | 5 | 9 |
| $d_3$, mmf | 14 | 10 | 10 | 14 |
| $d_4$, tmf | 27 | 27 | 27 | 27 |
| $d_4$, mmf | 3 | 2 | 2 | 2 |

One of the $d_2$ is the statement $d_2=0$, at (71,12,37); there the engine proves that all classes are permanent. "Found" means: some class of that degree supports a differential of exactly this length, the values are compared only by the blind test below. For φ and tmf in 71 rows the image in mmf supports one too; at (84,15,44) φ is zero on the source, and $C\tau$ decides. All columns are from runs to stem 95 without the cofibres of 2, η and ν and without the published classical $d_2$.

*The one that the engine does not find* is $d_4(\Delta^2h_0g^2)=\tau\Delta h_1d_0^2e_0^2$ at (88,17,48), the only one that §6 expects from mmf. It follows by hand (`proofs/c-motivic-d4-stem-88.md`): $\Delta^2h_0$ has $d_4=\tau Pd_0\Delta h_1$ in
mmf, which tmf shows; $g$ is a permanent cycle of mmf; and the product with $g^2$ is the printed value. The engine has no product by $g$ on mmf (and none on the sphere), and the source is $\tau$-torsion, so tmf does not see it. No table of
the algebraic Novikov spectral sequence of tmf is needed.

**Hidden extensions.** Let $a\in\pi_*$ be detected by $x$, and let $\alpha$ be 2, η or ν. If $\varphi(x)\neq0$ in $E_\infty$ of mmf and $\alpha$ times every element detected by $\varphi(x)$ is detected by $\varphi(y)$, then $\alpha a$ is not zero, and its filtration is at most that of $y$. If no class of a filtration between can live to $E_\infty$, then $\alpha a$ is
detected in the filtration of $y$, by a class with the image $\varphi(y)$.

| | rows |
|---|---|
| φ sees source and target, nothing lies between | 13 |
| φ is zero on the source, though the unit map is not: (32,6,17) and (57,10,30), two rows of IWX's Table 2 of hidden values | 2 |
| φ sees both, but the source is still open in the engine: (70,14,37) | 1 |

**The input, as stated in two sources.** Classically, Bruner and Rognes list all hidden extensions of tmf (preliminary version: Theorem 9.8, p. 315, by 2; Theorem 9.14, p. 323, by ν; Theorem 9.16, pp. 325–326, by η; each with its
$w_1$- or $w_2^4$-multiples as said there). Over $\mathbb C$, Isaksen, Kong, Li, Ruan and Zhu (arXiv 2302.09123v1, Theorem 4.1, Tables 7 to 9, pp. 31–32) list those of mmf by 2, η and ν in the Adams–Novikov spectral sequence, up to multiples of
$g$ and $\Delta^8$. For all 16 rows their tables have an entry whose source, times a power of $g$ and of τ, has the stem and weight of the row, with a target that fits too. This is a match of degrees (*ours*): the classes of the two spectral
sequences correspond by their Table 4 only for some of the factors ($h_0\leftrightarrow2$, $h_1$, $h_2$, $d$, $g$, $\Delta h_1$, $an\leftrightarrow2\Delta h_2$). The 13 rows were not written out one by one; they are in print, and no value depends on it.

**Stems 90 to 127.** For an extension in $\pi_*\mathrm{tmf}$ to say something about the sphere, its source has to be in the image of the unit map (Behrens, Mahowald and Quigley, arXiv 2011.08956v4, Theorem 1.2: the elements of $\pi_{\leq3}$,
$c_4^i\eta^{1,2}$, and the $c_4$-power torsion outside the stems $24k+3$). Classically, by the lists above:

- *by 2:* only $2\kappa_4\neq0$ in stem 110, apart from multiples by powers of $c_4$, which are not in the image. So $\pi_{110}$ has an element of order at least 4, which the atlas's $(\mathbb Z/2)^8\oplus(\mathbb Z/4)^2$ has, and its entry
  for the 2-primary part already uses $2\kappa_4$;
- *by η and ν:* $\nu\eta_4$ (97 to 100) and $\eta\nu_4$ (from 99, which is not in the image), both detected by $g^5$, that is $\bar\kappa^5$; $\nu\cdot\nu\nu_4$ (102 to 105), $\eta\cdot\eta_4\bar\kappa$ (117 to 118), $\nu\cdot\eta_1\eta_4$ (122 to 125), and $\eta\nu_5$
  (from 123, not in the image). Each says that a product in the sphere is not zero; none says anything about the order of a group.

So no group and no bound of the atlas changes. Nothing is missing among the sources for this.

**IWX's Table 2** lists 30 values of the unit map that are hidden, that is, of higher filtration than φ says. In 28 rows this fits: φ is zero on a class that lives, and mmf has a class that lives in the filtration of the value. Two rows have a misprinted degree. $\tau^3h_1e_0^2$ lies in (35,9,18), not (35,8,18): $e_0^2$ is in filtration 8. And
$Ph_2h_5j$ lies in (68,13,36), not (68,13,37), as their own Table 21 has it. With the corrected degrees both rows fit. (Read in arXiv 2001.04511v3, p. 98. In the atlas: `isaksen_wang_xu_2023_table_2_degrees`.)

**Beyond the published rows.** The full engine (with the cofibres of 2, η, ν and the classical $d_2$, as in §12) leaves 289 of 16,181 basis elements open to stem 96; with mmf and tmf it leaves 263. Seven more classes are permanent cycles:
62.8.1, 62.8.3, 63.9.1, 69.9.3, 76.8.0, 86.12.4 and 96.15.2 (stem, filtration, number in the table of `cmot`). Of two more only multiples are: $\tau^2$ times 88.9.0 and τ times 91.12.3; the classes themselves stay open. One supports a $d_3$: 94.38.8, the row $P^6i^2$ of IWX, (94,38,48). For 155 more vectors fewer pages are left. So most of what mmf gives was known to the engine by other rules; the gain in the
table above is mainly a second, independent reason. No group of the atlas changes.

**Checks.** No contradiction in any run. The blind test against the charts of IWX to stem 90 (4,971 degrees compared) has no violation, neither for the full engine nor for the run without the cofibres; with mmf 4,834 degrees are decided, 4,819 without. For the run without the cofibres all 294,799 facts to stem 95 follow from their premises alone; for the full run
(1,267,659 facts) this was not repeated. `tests/test_ext_mmf.py` makes the map anew to $t=36$ from a resolution of our own, and compares ℂ with ℝ.

**The range beyond stem 96.** The resolution over $A(2)$ is not the limit. $A(2)$ has 64 elements, so all its products fit in a table and the rest is addition of short bit vectors. A prototype in C++ (not yet in the repository) makes the same choices as `ext_motivic.py`; its save file is byte for byte that of the Python resolution at $t=60$, $100$ and $140$. Higher degrees are not compared.

Measured on 30 December 2026, one thread, AMD Ryzen 7 5700X, under load (8 to 18), so an idle machine is likely faster:

| $t$ | generators | time | memory | save file |
|---|---|---|---|---|
| 140 | 26,666 | 1.7 s (Python: 94 s) | | 9 MB |
| 200 | 96,023 | 6 to 14 s | 54 MB | 44 MB |
| 260 | 252,750 | 35 s | 160 MB | 147 MB |
| 360 | 859,445 | 156 s | 0.7 GB | not written |

Extrapolated, not measured: $t=500$ takes about 20 minutes, 3 GB of memory and 3 GB of disk. The Python that follows (reading, classes, products with $h_i$) takes 2 s at $t=140$ and 15 s and 120 MB at $t=200$. The lifts that give the products with the 15 named generators take 41 s at $t=140$ and 205 s at $t=200$ with two threads; with the products of $A(2)$ in a table in `cmot_resolution.hpp` they take 13 s and 118 s, with the same output.

What limits the range is elsewhere.

- *The map φ.* `unit_map_mmf.cpp` eliminates densely in the resolution over $A$. It was not timed here: its input is a save file of `cmot`, which was not opened. An estimate from the dimensions in `motivic-c-large.csv.gz`, an upper bound for dense elimination and no timing: the largest matrix has 0.2 GB at $t=140$ (stem 96), 4 GB at $t=170$ (stem 126) and 33 GB at $t=200$ (stem 150), and the work grows about a hundredfold from 140 to 170. So the present program is expected to reach a stem near 120, not 150. Further needs a lift that uses a faster elimination, for example inside `cmot`'s library.
- *Its input* is the stored resolution of `cmot` up to the same $t$ (16 GB at $t=232$). The program holds exponents in bytes, so $t\le254$.
- *The engine* takes 9 minutes and 4.7 GB to stem 96 and 37 minutes and 7.9 GB to stem 112, without mmf.
- *tmf.* The ring of Lin, Wang and Xu is a presentation and does not end at a stem; how far their differentials go is to be checked before a longer run.

**Not done.** The Adams differentials of mmf on τ-torsion classes; the product by $g$ and the hidden extensions of tmf as inputs of the engine; stems beyond 96 (see above).

```bash
uv run python scripts/tables/ext_mmf.py CMOT_SAVE_FILE --top 140 --stem 96 --out DIR     # about four minutes, nearly all in Python
uv run python scripts/stems/spectra_tables.py ... --mmf DIR --tmf LWX --max-stem 95 --out OUT     # LWX: the files tmf_AdamsE2_* of Zenodo 14272279
```

## Appendix: how the lemmas of IWX were sorted

Rows whose reason is a lemma were counted by this list; the others by the word in the table ($C\tau$, tmf or mmf, τ, a product).

| Kind | Lemmas |
|---|---|
| $C\tau$ | 5.10, 5.11, 5.15, 5.17, 5.22, 5.40, 5.41, 5.47, 5.49, 5.50, 5.53, 5.59, 5.61, 5.66, 5.67, 5.72, 5.73, 5.76, 5.77, 5.79, 5.80, 5.84, 5.85, 5.86, 7.62, 7.82 |
| tmf, mmf | 5.12, 5.60, 7.18 |
| Products | 5.3, 5.6, 5.14, 5.18, 5.28, 5.30, 5.34, 5.39, 5.44, 5.75 |
| τ | 5.62, 5.71, 5.74, 7.149, 7.13 |
| Squares | 5.5, 5.16 |
| Moss's higher Leibniz rule | 5.23, 5.24, 5.32, 5.33, 5.55 |
| $\langle\alpha,2,\theta_5\rangle$ | 5.35 |
| Moss's convergence theorem | 5.38, 5.42, 5.57, 5.64, 5.69, 5.78, 5.82, 7.83, 7.92 |
| Counting | 5.20, 5.48, 5.52, 7.6 |
| Shuffles, relations | 5.13, 5.25, 5.26, 5.31, 5.43, 5.45, 5.46, 5.51, 5.54, 5.56, 5.63, 5.65, 5.70, 5.81, 5.83, 5.87, 7.19, 7.20, 7.27, 7.35, 7.37, 7.67, 7.74, 7.76, 7.77, 7.95, 7.103, 7.105, 7.109, 7.113, 7.120, 7.127, 7.134, 7.147, 7.148 |
| Multiples of a known extension | 7.29, 7.66, 7.70, 7.112, 7.115, 7.121, 7.129, 7.132, 7.138, 7.140, 7.142, 7.143, 7.144, 7.150 |
