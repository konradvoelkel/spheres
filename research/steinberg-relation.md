# The Steinberg relation in motivic homotopy: a Lean proof from named hypotheses

> 2026-12-27, asked for by Konrad. State: the statement and its hypotheses are in `lean/AtlasOfSpheres/Theory/Conditional/SteinbergRelation.lean`, with the algebraic core of the proof; the rest of the proof is on paper (§2). A fresh reader (another instance of Claude) found no error in it. Not for 0.11.0.

## 1. What is to be proved

*Theorem (Hoyois 2018).* For every scheme $S$ the suspension of $\mathrm{st}\colon(\mathbb A^1\smallsetminus\{0,1\})_+\to\mathbb G_m\wedge\mathbb G_m$, $a\mapsto(a,1-a)$, is null in the pointed motivic homotopy category.

**The form for Lean** (`SteinbergRelation`). $S$ is quasi-compact and separated, so that it lies in our site. $Z$ is a pointed motivically fibrant space over $S$ and $n\ge0$. Let $\alpha\in\pi_{n+1}(Z(\mathbb G_m\times\mathbb G_m))$ be trivial wherever one of the coordinates is 1. Then $\alpha$ is trivial at each point $(a,b)$ with $a+b=1$.

*Why this is the theorem.* For fibrant $Z$ we have $[\Sigma(X_+),Z]=\pi_1(Z(X))$, and $[\Sigma(\mathbb G_m\wedge\mathbb G_m),Z]$ is the subgroup of the $\alpha\in\pi_1(Z(\mathbb G_m^2))$ that are trivial on both axes. It is the whole subgroup, and injects, because the axes split off after one suspension. So the statement for $n=0$ and all $Z$ says that $\Sigma\,\mathrm{st}$ induces the trivial map on $[-,Z]$ for all $Z$, that is, that it is null. This translation is not in Lean yet. It also uses that the library's fibrant spaces are those of the literature, which is not formalized. Hoyois proves a little more: already the Zariski localization makes $\Sigma\,\mathrm{st}$ null.

**What it adds.** In `MilnorWitt.lean` the relation $[a][1-a]=0$ is one of the four relations by which $K^{MW}_*$ is *defined* there. Here nothing of the kind is assumed: $K^{MW}$ does not occur, and the relation is about maps of spaces. No circle.

**The base point.** With $\mathbb A^1\smallsetminus\{0,1\}$ in place of $(\mathbb A^1\smallsetminus\{0,1\})_+$ the statement is weaker and gives no relation between symbols; Hoyois (p. 1) says that Hu and Kriz prove only that one, and cites Druzhinin, arXiv 1809.00087v3. In v6, 1.2.2, Druzhinin withdraws these doubts and credits Hu and Kriz with the original proof. They do not write out how the point over $a=0$ is joined to the base point; the lines that do it lie in their $V$. In our form the added base point is there: $\pi_{n+1}(Z(X))$ is taken at the base point of $Z$, and $\alpha$ at $(a,1-a)$ is compared with 1, not with a constant.

## 2. The argument

It follows Hoyois, but without the blow-up and without a suspension: only gluing for Zariski squares and $\mathbb A^1$-invariance. This version is ours. Write $G=\pi_{n+1}(Z(-))$ and $P=\pi_n(Z(-))$.

*The plane.* $\mathbb A^2$ with coordinates $x,z$, and $y=1+xz$. Opens: $V=\{y\ne0\}$, $T=\{xz\ne0\}$. They cover $\mathbb A^2$. Where $x\ne0$, the coordinates $(x,y)$ give $\{x\ne0\}=\mathbb G_m\times\mathbb A^1$ and $V\cap\{x\ne0\}=\mathbb G_m\times\mathbb G_m$; and $T\subset\{x\neq0\}$. So there are two squares with the same $T$ and, up to isomorphism, the same $T'=V\cap T$: one covers $\mathbb A^2$ by $V$ and $T$, the other covers $\{x\ne0\}$ by $\mathbb G_m^2$ and $T$. Where $x\ne0$, the line $z=0$ is $y=1$. This $V$ is $\{y-1=xz,\ y\ne0\}$ of Hu and Kriz.

*Step 1: every $\alpha\in G(\mathbb G_m^2)$ that is trivial on $\mathbb G_m\times1$ is the restriction of a $\beta\in G(V)$.*
1. The boundary of $\alpha|_{T'}$ in $P(\{x\ne0\})$ is trivial, as $\alpha$ comes from $\mathbb G_m^2$. By naturality the boundary in $P(\mathbb A^2)$ goes to it. $P(\mathbb A^2)\to P(\{x\ne0\})$ is injective: $P(\mathbb A^2)=P(S)$, and $\{x\ne0\}$ has a point over $S$. So the boundary in $P(\mathbb A^2)$ is trivial.
2. Hence $\alpha|_{T'}=v|_{T'}\cdot t|_{T'}$ with $v\in G(V)$, $t\in G(T)$. Then $v^{-1}\alpha$ and $t$ agree on $T'$ and glue to $\gamma\in G(\{x\ne0\})$.
3. $\gamma$ comes from the line $z=0$ ($\mathbb A^1$-invariance), and there it is $v^{-1}$, since $\alpha$ is trivial. The line $z=0$ in $V$ is a whole $\mathbb A^1$, so $v$ is constant on it, from $c\in G(S)$. So $\alpha=v\cdot c^{-1}$ on $\mathbb G_m^2$.

*Step 2.* By symmetry $\alpha$ is also the restriction of a class $\beta'$ on $W=\{x-1=yz,\ x\ne0\}$.

*Step 3: the three lines.* $\ell_V\colon\mathbb A^1\smallsetminus1\to V$, $a\mapsto(x,y,z)=(a,1-a,-1)$, and $\ell_W\colon\mathbb A^1\smallsetminus0\to W$, $a\mapsto(a,1-a,-1)$. On $\mathbb A^1\smallsetminus\{0,1\}$ both are $\mathrm{st}$. So $\ell_V^*\beta$ and $\ell_W^*\beta'$ glue to a class on $\mathbb A^1$, which is constant. So $\mathrm{st}^*\alpha$ is constant, with the value of $\beta$ at $(0,1,-1)$. Along $(0,1,z)$ this is the value at $(0,1,0)$, along $(x,1,0)$ the value at $(1,1,0)$, and that is $\alpha(1,1)=1$. ∎

*The equations, checked by hand.* $V$: $y-1=xz$. For $(a,1-a,-1)$: $-a=-a$, and $y=1-a\neq0$. For $(0,1,z)$: $0=0$, $y=1$. For $(x,1,0)$: $0=0$, $y=1$. $W$: $x-1=yz$. For $(a,1-a,-1)$: $a-1=-(1-a)$, and $x=a\ne0$.

## 3. The hypotheses

| Name | What it says | Where it is true | Can it be proved here? |
|---|---|---|---|
| `MayerVietoris Z n` | for distinguished squares: classes that agree on $W$ glue; a boundary map $\pi_{n+1}(Z(W))\to\pi_n(Z(X))$, natural, whose fibre over the base point is the set of products $u|\cdot v|$ | every motivically fibrant $Z$: its values on such a square are a homotopy pullback | probably: `hoPushoutπ` is a localizing map, and `MotivicFibrantCoproduct.lean` has the proof for disjoint squares. Missing: the exact sequence of a homotopy pullback |
| `LineInvariant Z n` | $U\times\mathbb A^1\to U$ induces bijections on $\pi_{n+1}$ and $\pi_n$ | every motivically fibrant $Z$ | probably, by the same lemma (`isWeakHomotopyEquivalence_map_of_lift`) |

Neither mentions the Steinberg relation, $\mathbb G_m$ or Lemma 2 of Hu and Kriz. That lemma is not assumed; step 1 takes its place. If both are proved, the theorem has no hypotheses left. The aim is that, not a conditional theorem.

## 4. The plan

1. *Core* (in Lean): the group theory of steps 1 and 3, `exists_extension` and `st_eq_one`.
2. *The schemes*: $\mathbb A^2$, $V$, $T$, $W$ as objects of the site, three squares as `DistSquare` (the two of step 1 and $\mathbb A^1=(\mathbb A^1\smallsetminus1)\cup(\mathbb A^1\smallsetminus0)$), the lines as maps. The $W$ of a `DistSquare` is a chosen pullback, so the two $T'$ need an isomorphism between them. First over affine $S$, with rings; then over all quasi-compact separated $S$ by pullback from $\operatorname{Spec}\mathbb Z$. This is the long part.
3. *The conditional theorem* from 1 and 2.
4. *`LineInvariant`*, then *`MayerVietoris`*, as theorems on fibrant spaces.
5. *The translation* to $\Sigma\,\mathrm{st}$ and the symbols $[a][1-a]$ in $\pi_1$ of a fibrant replacement of $S^1\wedge\mathbb G_m\wedge\mathbb G_m$.

**Stop and ask** if step 4 needs a new theory of homotopy pullbacks.

## 5. Sources

- M. Hoyois, *The Steinberg relation* (2018), 2 pages, read in full.
- P. Hu, I. Kriz, *The Steinberg relation in $\mathbb A^1$-stable homotopy*, IMRN 2001, 907–912, read in the text layer.
- A. Druzhinin, arXiv 1809.00087v6: the introduction and 1.2.2 on Hu and Kriz; the proof was not read.
