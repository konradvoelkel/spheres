# Conventions

These conventions are normative for every entry (conventions version {{conventions_version}}).

## Spheres

$$
S^{p,q} := S^{p-q}_s \wedge \mathbb{G}_m^{\wedge q},\qquad s := p-q\ \text{(simplicial degree)},\quad w := q\ \text{(weight)}.
$$

So $S^{1,0}=S^1_s$, $S^{1,1}=\mathbb{G}_m$, $S^{2,1}\simeq\mathbb{P}^1\simeq\mathbb{A}^1/\mathbb{G}_m$, $\mathbb{A}^n\smallsetminus0\simeq S^{2n-1,n}$ and $(\mathbb{P}^1)^{\wedge n}\simeq S^{2n,n}$. Unstable spheres need $p\geq q\geq0$; negative spheres exist only stably. The spheres $\mathbb{G}_m^{\wedge q}=S^{q,q}$ are not $\mathbb{A}^1$-connected ("twisted 0-spheres", Morel), which is why the atlas starts at $s\geq1$ for most results.

## Homotopy sheaves and groups

$\pi_{a,b}(X)$ is the Nisnevich sheaf associated with $U\mapsto[S^{a,b}\wedge U_+,X]_{\mathbb{A}^1,*}$. For $a-b\geq1$ and $X$ connected, $\pi_{a,b}(X)\cong(\pi^{\mathbb{A}^1}_{a-b}X)_{-b}$ (Morel's theorem on $\mathbb{G}_m$-loop spaces), where $M_{-1}$ is the contraction.

- **Sheaf** view: the sheaf itself, written in bold ($\GW$, $\KMW_n$, $\W$).
- **Sections** view: its value on the base, e.g. $\mathrm{GW}(k)=[S^{3,2},S^{3,2}]$ over $k$. Where the atlas records only the sheaf, the sections view shows the sheaf, marked "sh", unless a cited evaluation is known (for instance $\GW(\mathbb{C})=\mathbb{Z}$).

Some papers write $\pi_{i,j}$ for maps out of $S^i_s\wedge\mathbb{G}_m^{\wedge j}$; that is $\pi_{i+j,j}$ here. Entries citing such papers say so.

## Coordinates of the grid

| name | formula | meaning |
|---|---|---|
| topological stem | $k=a-p$ | what complex realization sees: $\pi_a(S^p)$ |
| weight shift | $t=b-q$ | rows of the grid |
| Milnor–Witt stem | $m=k-t=(a-b)-(p-q)$ | what real realization sees: $\pi_{a-b}(S^{p-q})$ |

The default grid plots $x=m$, $y=t$. Morel's connectivity theorem makes the half-plane $m<0$ vanish (over perfect fields), and Morel's computation fills the column $m=0$ with Milnor–Witt K-theory. The topological view plots $x=k$ instead.

## Values

$\KMW_n$ is unramified Milnor–Witt K-theory, $\KM_n$ Milnor K-theory, $\GW=\KMW_0$, $\W\cong\KMW_{n}$ for $n<0$, $\GWsh^j_i$ Grothendieck–Witt (Hermitian K-theory) sheaves. $A\mathbin{.}B$ denotes an extension with subobject $A$ and quotient $B$, as in the ATLAS of Finite Groups; the entry says whether it is known to split.

## Status and verification

Two separate questions, two separate fields.

| status | meaning |
|---|---|
| proved | a published or posted proof exists (cited with a locator) |
| conditional | proved assuming the linked entries |
| conjecture | stated as a conjecture in the cited source |
| open / unknown | no determination is known to the curators; partial information is given as bounds |

| verification | meaning |
|---|---|
| unverified | not yet checked against the source |
| citation checked | the cited statement was read at the stated locator and says what the entry says |
| expert reviewed | read by the editor |

Cells that come from a **family** (a parameterized result) or a **rule** (vanishing, or an isomorphism such as the Hopf fibration) are derived; their drawer names the source and, for transported values, where they came from.

## Realizations

| realization | needs | $S^{p,q}\mapsto$ | $\pi_{a,b}(S^{p,q})\to$ |
|---|---|---|---|
| complex | $k\subset\mathbb{C}$ | $S^p$ | $\pi_a(S^p)$ |
| real | $k\subset\mathbb{R}$ | $S^{p-q}$ | $\pi_{a-b}(S^{p-q})$ |
| $C_2$-equivariant | $k\subset\mathbb{R}$ | $S^{(p-q)+q\sigma}$ | $\pi^{C_2}_{(a-b)+b\sigma}(S^{(p-q)+q\sigma})$ |
| étale | $k$ finite | $\ell$-complete $S^p$ | $\pi_a(S^p)^\wedge_\ell$ |
| $\mathbb{P}^1$-stabilization | any | $\Sigma^\infty_{\mathbb{P}^1}$ | $\pi_{a-p,\,b-q}(\mathbb{1})$ |

The target group of each realization is computed from the indices; an entry only adds what is known about the induced map.
