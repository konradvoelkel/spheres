# The Steinberg relation in motivic homotopy: a Lean proof

> 2026-12-27, asked for by Konrad. State: *proved in Lean, without hypotheses*, for every pointed motivically fibrant space over a quasi-compact separated base (`MotSpaceFtOn.steinbergRelation` in `lean/AtlasOfSpheres/Theory/Motivic/MotivicSteinberg.lean`). Since 2026-12-28 also in Lean: the suspended map $\Sigma\,\mathrm{st}$ is null, and $[a][1-a]=0$ (`MotivicSteinbergNull.lean`, §4). Not in Lean: that our fibrant spaces are those of the literature. A fresh reader (another instance of Claude) found no error in the argument of §2 before it was formalized.

## 1. What is to be proved

*Theorem (Hoyois 2018).* For every scheme $S$ the suspension of $\mathrm{st}\colon(\mathbb A^1\smallsetminus\{0,1\})_+\to\mathbb G_m\wedge\mathbb G_m$, $a\mapsto(a,1-a)$, is null in the pointed motivic homotopy category.

**The form in Lean** (`SteinbergRelation`). $S$ is quasi-compact and separated, so that it lies in our site. $Z$ is a pointed motivically fibrant space over $S$ and $n\ge0$. Let $\alpha\in\pi_{n+1}(Z(\mathbb G_m\times\mathbb G_m))$ be trivial wherever one of the coordinates is 1. Then $\alpha$ is trivial at each point $(a,b)$ with $a+b=1$.

*Why this is the theorem.* For fibrant $Z$ we have $[\Sigma(X_+),Z]=\pi_1(Z(X))$, and $[\Sigma(\mathbb G_m\wedge\mathbb G_m),Z]$ is the subgroup of the $\alpha\in\pi_1(Z(\mathbb G_m^2))$ that are trivial on both axes. It is the whole subgroup, and injects, because the axes split off after one suspension. So the statement for $n=0$ and all $Z$ says that $\Sigma\,\mathrm{st}$ induces the trivial map on $[-,Z]$ for all $Z$, that is, that it is null. In Lean the statement that it is null is proved directly (§4), without the subgroup. To read it in the motivic homotopy category one uses that the library's fibrant spaces are those of the literature, which is not formalized. Hoyois proves a little more: already the Zariski localization makes $\Sigma\,\mathrm{st}$ null.

This covers quasi-compact separated $S$. The general case follows on paper by base change from $\operatorname{Spec}\mathbb Z$, where $\mathrm{st}$ is already defined.

**What it adds.** In `MilnorWitt.lean` the relation $[a][1-a]=0$ is one of the four relations by which $K^{MW}_*$ is *defined* there. Here nothing of the kind is assumed: $K^{MW}$ does not occur, and the relation is about maps of spaces. No circle.

**The base point.** With $\mathbb A^1\smallsetminus\{0,1\}$ in place of $(\mathbb A^1\smallsetminus\{0,1\})_+$ the statement is weaker and gives only that $[a][1-a]$ does not depend on $a$, not that it is 0; Hoyois (p. 1) says that Hu and Kriz prove only that one, and cites Druzhinin, arXiv 1809.00087v3. In v6, 1.2.2, Druzhinin withdraws these doubts and credits Hu and Kriz with the original proof. They do not write out how the point over $a=0$ is joined to the base point; the lines that do it lie in their $V$. In our form the added base point is there: $\pi_{n+1}(Z(X))$ is taken at the base point of $Z$, and $\alpha$ at $(a,1-a)$ is compared with 1, not with a constant.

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

*In Lean* step 1 is `injective_map_plane` (the injectivity in part 1), `MayerVietoris.exists_mul` (the rest of part 1, and part 2, for functions $e,f,g$ such that $f$ and $eg$ generate the unit ideal) and `exists_extension` (part 3). Step 2 (by `gmSwap`) and step 3 are in `Steinberg.steinbergRelation`. Both $T'$ are described by the maps into them, so no isomorphism of schemes is written down, and maps are compared on coordinates (`AffinePoints.lean`), over every base at once.

## 3. The two inputs

| Name | What it says | Proof in Lean |
|---|---|---|
| `MayerVietoris G P` | for two opens that cover: a natural boundary $G(V\cap W)\to P(V\cup W)$, trivial on classes from the first open; a class with trivial boundary is a product; classes that agree on the intersection glue | `SPsh.mayerVietoris`. On representatives of the site the comparison map of the homotopy pushout is one of the localizing maps, so maps to $Z$ see it as a weak equivalence (`isWeakHomotopyEquivalence_map_of_lift`, `MotivicFibrantCoproduct.lean`); `MotivicSteinberg.lean` carries this over to all squares of two opens. Maps out of the homotopy pushout are a pullback along a Kan fibration (`isPullback_hoPushout`, `MotivicFibrantCriterion.lean`), and that has the boundary (`KanComplex/MayerVietoris.lean`, `MotivicMayerVietoris.lean`) |
| `LineInvariant G P` | every class over $U\times\mathbb A^1$ comes from $U$ | `SPsh.lineInvariant`, by the same lemma (`isWeakHomotopyEquivalence_map_of_lift`) |

They hold for $G=\pi_{n+1}(Z(-))$ and $P=\pi_n(Z(-))$ for every fibrant $Z$; in Lean first for the isomorphic presheaf $V\mapsto\mathrm{Map}(yV,Z)$. Neither mentions the Steinberg relation, $\mathbb G_m$ or Lemma 2 of Hu and Kriz; step 1 takes the place of that lemma.

## 4. The suspended map and the symbols

`lean/AtlasOfSpheres/Theory/Motivic/MotivicSteinbergNull.lean`, over every quasi-compact separated $S$, without hypotheses:

- *$\Sigma\,\mathrm{st}$ is null* (`isNull_circle_steinbergMap`). `IsNull f` says that $f\colon X\to Y$, followed by $Y\to RY$ to the fibrant replacement, is pointed homotopic to the constant map; equivalently, that this holds after every map from $Y$ to a fibrant space (`isNull_iff`).
- *$[a][1-a]=0$* (`symbol_eq_one`): for units with $a+b=1$ on a smooth $U$ the loop $s\mapsto s\wedge a\wedge b$ is trivial in $\pi_1$ of $R(S^1\wedge\mathbb G_m\wedge\mathbb G_m)(U)$.

*The argument.* Let $\varphi\colon S^1\wedge\mathbb G_m\wedge\mathbb G_m\to Z$ with $Z$ fibrant. The two coordinates of $\mathbb G_m^2$ give a loop in $Z(\mathbb G_m^2)$, whose class $\alpha\in\pi_1$ is trivial on both axes, because there the smash product is the base point. So it is trivial at $(a,1-a)$: over $\mathbb A^1\smallsetminus\{0,1\}$ there is an edge in $\Omega Z$ from $a\wedge(1-a)$ to the base point. By Yoneda an edge over $U$ is a pointed homotopy of maps out of $(yU)_+$ (`SPshPlus.lean`), and its adjoint is the null homotopy. It is not needed that $[\Sigma(\mathbb G_m\wedge\mathbb G_m),Z]$ injects into $\pi_1(Z(\mathbb G_m^2))$.

*What is left:*

1. That `IsNull` is the vanishing in the pointed motivic homotopy category. It needs that the library's fibrant spaces are those of the literature, and that the source is cofibrant; the library has no model structure on motivic spaces. This is open for the whole motivic part, not only here.
2. Bases that are not quasi-compact and separated (on paper by base change, §1).

## 5. Sources

- M. Hoyois, *The Steinberg relation* (2018), 2 pages, read in full.
- P. Hu, I. Kriz, *The Steinberg relation in $\mathbb A^1$-stable homotopy*, IMRN 2001, 907–912, read in the text layer.
- A. Druzhinin, arXiv 1809.00087v6: the introduction and 1.2.2 on Hu and Kriz; the proof was not read.
