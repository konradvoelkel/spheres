# Conventions

These conventions hold for every entry. Indexing differs across the literature; entries that cite a paper with other conventions say so.

## Motivic spheres

$$
S^{p,q} := S^{p-q}_s \wedge \mathbb{G}_m^{\wedge q},\qquad p-q\ \text{(simplicial degree)},\quad w := q\ \text{(weight)}.
$$

The simplicial degree is always written $p-q$. The letter $s$ is kept for the topological degree (the stem) of the stable groups $\pi_{s,w}$ below; earlier versions of these conventions wrote $s:=p-q$.

So $S^{1,0}=S^1_s$, $S^{1,1}=\mathbb{G}_m$, $S^{2,1}\simeq\mathbb{P}^1$, $\mathbb{A}^n\smallsetminus0\simeq S^{2n-1,n}$ and $(\mathbb{P}^1)^{\wedge n}\simeq S^{2n,n}$. Unstable spheres need $p\geq q\geq0$. The spheres $\mathbb{G}_m^{\wedge q}=S^{q,q}$ are not $\mathbb{A}^1$-connected ("twisted 0-spheres", Morel).

**Unstable.** $\pi_{a,b}(X)$ is the Nisnevich sheaf associated with $U\mapsto[S^{a,b}\wedge U_+,X]_{\mathbb{A}^1,*}$. For $a-b\geq1$ and $X$ connected, $\pi_{a,b}(X)\cong(\pi^{\mathbb{A}^1}_{a-b}X)_{-b}$. Grid of a sphere $S^{p,q}$: columns the Milnor–Witt stem $m=(a-b)-(p-q)$, rows the weight shift $t=b-q$; the topological view uses the stem $k=a-p$ instead.

**Stable.** $\pi_{s,w}(\mathbb{1})=[S^{s,w},\mathbb{1}]$ in $\mathrm{SH}(k)$, with stem $s$ and weight $w$. Grid: columns the Milnor–Witt stem $m=s-w$, rows the weight $w$; the topological view uses the stem $s$ instead.

**Sheaves and groups.** The *sheaf* view shows the sheaf itself, in bold ($\GW$, $\KMW_n$, $\W$); the *sections* view its value on the base, for instance $\mathrm{GW}(k)$. Where only the sheaf is recorded, the sections view shows the sheaf, marked "sh", unless a cited evaluation is known (for instance $\GW(\mathbb{C})=\mathbb{Z}$).

## Motivic, η inverted

$\pi_m(\mathbb{1}_k[\eta^{-1}])$, the homotopy groups of the $\eta$-periodic motivic sphere over a field $k$ of characteristic $\neq2$. Since $\eta$ is inverted, $\pi_{s,w}(\mathbb{1}[\eta^{-1}])$ depends only on the Milnor–Witt stem $m=s-w$: the atlas has the one index $m$ and a grid with one row per base, like the classical stable atlas. The map that inverts $\eta$ sends $\pi_{s,w}(\mathbb{1})$ to $\pi_{s-w}(\mathbb{1}[\eta^{-1}])$ over the same base.

## Classical spheres

$\pi_i(S^n)$ for $n\geq1$; grid columns the stem $k=i-n$, rows the dimension $n$. Stable stems $\pi^s_k=\pi_{n+k}(S^n)$ for $n>k+1$.

## $C_2$-equivariant spheres

As in Dugger–Isaksen: $S^{p,q}$ is the one-point compactification of $p-q$ copies of the trivial and $q$ copies of the sign representation, that is $S^{(p-q)+q\sigma}$. The unstable atlas lists $\pi^{C_2}_{a,b}(S^{p,q})$, the stable one the $RO(C_2)$-graded stems $\pi^{C_2}_{s,w}$, with the same grids as the motivic atlases. In values, $\pi^s_k$ marks a summand that the fixed point map splits off. A value that is $\pi^s_k$ alone is shown as the group of that stem; the drawer keeps the symbol. Araki–Iriye index by $(p,q)$ with $s=p+q$ and $w=p$.

*Coweight*: $C_2$-equivariant sources (Guillou–Isaksen, for instance) call $s-w$ the coweight. It is the Milnor–Witt stem $m=s-w$ of the grids here; the atlas uses the word only as a synonym of $m$.

## Étale spheres

$\pi_i((S^n)^\wedge_\ell)$, the homotopy of the $\ell$-completed sphere; over a separably closed field of characteristic $\neq\ell$ this is what the étale realization of $S^{p,q}$ gives, with $n=p$. Galois weights over finite fields are not recorded yet. The values are those of the classical atlas, completed: $\pi_i((S^n)^\wedge_\ell)\cong\pi_i(S^n)\otimes\mathbb{Z}_\ell$ (Bousfield–Kan), so $\mathbb{Z}$ becomes $\mathbb{Z}_\ell$ and $\mathbb{Z}/n$ becomes $(\mathbb{Z}/n)^\wedge_\ell$, which is the $\ell$-primary part of $\mathbb{Z}/n$; $\ell$ stays a parameter.

## Maps

| map | from → to | indices |
|---|---|---|
| complex realization | motivic → classical, $k\subset\mathbb{C}$ | $\pi_{a,b}(S^{p,q})\to\pi_a(S^p)$; $\pi_{s,w}\to\pi^s_s$ |
| real realization | motivic → classical, $k\subset\mathbb{R}$ | $\pi_{a,b}(S^{p,q})\to\pi_{a-b}(S^{p-q})$; $\pi_{s,w}\to\pi^s_{s-w}$ |
| $C_2$-realization | motivic → $C_2$, $k\subset\mathbb{R}$ | same indices |
| étale realization | motivic → étale, $k$ separably closed | $\pi_{a,b}(S^{p,q})\to\pi_a((S^p)^\wedge_\ell)$ |
| stabilization | unstable → stable, in each theory | $\pi_{a,b}(S^{p,q})\to\pi_{a-p,\,b-q}$; $\pi_i(S^n)\to\pi^s_{i-n}$ |
| fixed points | $C_2$ → classical | $\pi^{C_2}_{s,w}\to\pi_{s-w}$ |
| underlying | $C_2$ → classical | $\pi^{C_2}_{s,w}\to\pi^s_s$ |
| $\ell$-completion | classical → étale | same indices |
| inverting $\eta$ | motivic stable → $\eta$-periodic, char $\neq2$ | $\pi_{s,w}\to\pi_{s-w}$ |

## Values

$\KMW_n$ is unramified Milnor–Witt K-theory, $\KM_n$ Milnor K-theory, $\GW=\KMW_0$, $\W\cong\KMW_{n}$ for $n<0$, $\GWsh^j_i$ Grothendieck–Witt sheaves. $A\mathbin{.}B$ denotes an extension with subobject $A$ and quotient $B$, as in the ATLAS of Finite Groups. $\mathbb{Z}_\ell$ are the $\ell$-adic integers and $A^\wedge_\ell=A\otimes\mathbb{Z}_\ell$ the $\ell$-adic completion of a finitely generated group $A$ (plain notation `Z_l`, `(A)^_l`).

## Status and verification

| status | meaning |
|---|---|
| proved | a published or posted proof exists (cited with a locator) |
| announced | stated by its authors without a proof (an announcement, e.g. a note in the Proc. Japan Acad.), cited with a locator; where a proof exists for the same value, that one is shown |
| conditional | proved assuming the linked entries, or resting on an unaudited formalization (a machine effort, then never above "unverified") |
| conjecture | stated as a conjecture in the cited source |
| open / unknown | no determination is known to the curators; partial information is given as bounds |
| bound only | an open item whose bounds hold, while the groups it is about take their value from other sources (the image of J as a summand of a known stem); not listed among the open problems |

| verification | meaning |
|---|---|
| unverified | not yet checked against the source |
| citation checked | the cited statement was read at the stated locator and says what the entry says |
| proved in Lean | every Lean statement of the item is proved on mathlib and TauCeti, with no `sorry` and no placeholder (shown beside the verification; the last step, there is no expert review) |

Cells carried over from another atlas along a proved isomorphism, or completed along the $\ell$-completion, are marked "↔" and name the map and the source; they take the weaker status and verification of the two.

## Coefficients

The row *Coeff.* above each grid shows the groups with other coefficients: **ℤ** (the integral groups, the default), **ℚ** ($\otimes\mathbb{Q}$), **ℤ₍ₚ₎** ($\otimes\mathbb{Z}_{(p)}$, localized at $p$), **∧ₚ** ($\otimes\mathbb{Z}_p$, completed at $p$) and **[1/char]** (the characteristic of the base inverted, offered only where a base fixes its characteristic), with the prime $p$ chosen beside them. The address bar keeps the choice. In a view other than ℤ a cell shows, in this order:

- a value **proved** for that localization: a source states the $p$-complete, rationalized or characteristic-inverted group;
- else a value **computed by the atlas** from the cell's integral value, where that value is an explicit finitely generated group ($\mathbb{Z}$, $\mathbb{Z}/n$, sums): $\otimes\mathbb{Q}$ kills the torsion, $\otimes\mathbb{Z}_{(p)}$ and $\otimes\mathbb{Z}_p$ keep the $p$-primary torsion, [1/char] drops the torsion at the characteristic (characteristic 0 inverts nothing); where the answer depends on a characteristic the base does not fix, nothing is computed. Set in the formula font with the view's mark in colour. For ∧ₚ this is the group of the $p$-completed sphere only when the group one degree lower is finitely generated too; the drawer says so, and the atlas does not check it;
- else the integral value, muted, with the mark ℤ: nothing is computed from $\mathrm{GW}(k)$, $\mathrm{K}^{\mathrm{MW}}_n(k)$, an extension that need not split, or an unknown group.

A cell whose only value is localized differently shows nothing in that view. Rationalized values show only in the ℚ view. On the 2-primary base of the classical atlases, a cell with no value of its own shows the 2-completion of its integral value, computed the same way (views ℤ and ∧₂). Computed values are display only: they are not statements, are not carried to other atlases and have no Lean statement.

## Legend of the grid

| mark | meaning |
|---|---|
| ✓ | proved |
| ✓* | announced: stated without a published proof |
| ◐ | conditional |
| ◇ | conjecture (also a dashed outline) |
| ? | open / unknown |
| ∎ after the status mark | proved in Lean: the Lean statement of this value is proved on mathlib and TauCeti, with no `sorry` and no placeholder; the drawer links it |
| ↔ before the status mark | value carried over from another atlas along a proved isomorphism or an $\ell$-completion; it names the map and the source |
| dotted underline | unverified |
| grey value | a vanishing given by a rule |
| sh (top left) | the sheaf, shown in the sections view because no evaluation on the base is recorded |
| ∧₂, ℚ, [1/p] before a muted value | the cell has no integral value, only a localized one: 2-complete, rationalized (only in the ⊗ℚ view), characteristic inverted; it is not the group |
| ∧₂, ℚ, [1/p] (small second line) | a localized value under the integral value, when the cell has both |
| † before the status mark | the value holds only with more hypotheses on the base than the base shown gives (char ≠ 2, $k$ nonreal, …); the drawer names them |
| view's mark in colour (bottom left) | in a coefficients view: computed by the atlas from the integral value |
| ℤ, muted (bottom left) | in a coefficients view: the integral value, nothing computed |
| ⚠ (top left) | a proved value differs from the one the atlas computes |
| · | nothing here, but a map from another atlas lands on this cell |
| hatched | nothing catalogued (click for details) |
| frame | the selected cell; the atlas buttons open the corresponding cell |
