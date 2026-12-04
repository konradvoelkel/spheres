# Conventions

These conventions hold for every entry. Indexing differs across the literature; entries that cite a paper with other conventions say so.

## Motivic spheres

$$
S^{p,q} := S^{p-q}_s \wedge \mathbb{G}_m^{\wedge q},\qquad s := p-q\ \text{(simplicial degree)},\quad w := q\ \text{(weight)}.
$$

So $S^{1,0}=S^1_s$, $S^{1,1}=\mathbb{G}_m$, $S^{2,1}\simeq\mathbb{P}^1$, $\mathbb{A}^n\smallsetminus0\simeq S^{2n-1,n}$ and $(\mathbb{P}^1)^{\wedge n}\simeq S^{2n,n}$. Unstable spheres need $p\geq q\geq0$. The spheres $\mathbb{G}_m^{\wedge q}=S^{q,q}$ are not $\mathbb{A}^1$-connected ("twisted 0-spheres", Morel).

**Unstable.** $\pi_{a,b}(X)$ is the Nisnevich sheaf associated with $U\mapsto[S^{a,b}\wedge U_+,X]_{\mathbb{A}^1,*}$. For $a-b\geq1$ and $X$ connected, $\pi_{a,b}(X)\cong(\pi^{\mathbb{A}^1}_{a-b}X)_{-b}$. Grid of a sphere $S^{p,q}$: columns the Milnor–Witt stem $m=(a-b)-(p-q)$, rows the weight shift $t=b-q$; the topological view uses the stem $k=a-p$ instead.

**Stable.** $\pi_{s,w}(\mathbb{1})=[S^{s,w},\mathbb{1}]$ in $\mathrm{SH}(k)$. Grid: columns the Milnor–Witt stem $m=s-w$, rows the weight $w$.

**Sheaves and groups.** The *sheaf* view shows the sheaf itself, in bold ($\GW$, $\KMW_n$, $\W$); the *sections* view its value on the base, for instance $\mathrm{GW}(k)$. Where only the sheaf is recorded, the sections view shows the sheaf, marked "sh", unless a cited evaluation is known (for instance $\GW(\mathbb{C})=\mathbb{Z}$).

## Classical spheres

$\pi_i(S^n)$ for $n\geq1$; grid columns the stem $k=i-n$, rows the dimension $n$. Stable stems $\pi^s_k=\pi_{n+k}(S^n)$ for $n>k+1$.

## $C_2$-equivariant spheres

As in Dugger–Isaksen: $S^{p,q}$ is the one-point compactification of $p-q$ copies of the trivial and $q$ copies of the sign representation, that is $S^{(p-q)+q\sigma}$. The unstable atlas lists $\pi^{C_2}_{a,b}(S^{p,q})$, the stable one the $RO(C_2)$-graded stems $\pi^{C_2}_{s,w}$, with the same grids as the motivic atlases. In values, $\pi^s_k$ marks a summand that the fixed point map splits off. Araki–Iriye index by $(p,q)$ with $s=p+q$ and $w=p$.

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

## Values

$\KMW_n$ is unramified Milnor–Witt K-theory, $\KM_n$ Milnor K-theory, $\GW=\KMW_0$, $\W\cong\KMW_{n}$ for $n<0$, $\GWsh^j_i$ Grothendieck–Witt sheaves. $A\mathbin{.}B$ denotes an extension with subobject $A$ and quotient $B$, as in the ATLAS of Finite Groups. $\mathbb{Z}_\ell$ are the $\ell$-adic integers and $A^\wedge_\ell=A\otimes\mathbb{Z}_\ell$ the $\ell$-adic completion of a finitely generated group $A$ (plain notation `Z_l`, `(A)^_l`).

## Status and verification

| status | meaning |
|---|---|
| proved | a published or posted proof exists (cited with a locator) |
| announced | stated by its authors without a proof (an announcement, e.g. a note in the Proc. Japan Acad.), cited with a locator; where a proof exists for the same value, that one is shown |
| conditional | proved assuming the linked entries |
| conjecture | stated as a conjecture in the cited source |
| open / unknown | no determination is known to the curators; partial information is given as bounds |

| verification | meaning |
|---|---|
| unverified | not yet checked against the source |
| citation checked | the cited statement was read at the stated locator and says what the entry says |
| expert reviewed | read by the editor |

Cells carried over from another atlas along a proved isomorphism, or completed along the $\ell$-completion, are marked "↔" and name the map and the source; they take the weaker status and verification of the two.
