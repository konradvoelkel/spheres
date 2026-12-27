Physicists meet the first stems when they ask what stays the same under every continuous change of a system. The answers are finite groups such as $\mathbb{Z}/2$, $\mathbb{Z}/16$ and $\mathbb{Z}/24$. We describe two places where this happens, and we say each time what is a theorem, what is a conjecture and what is a physical argument. A third place, Witten's anomaly, is in the [essay on Bott periodicity](/notes/bott-periodicity/).

## Phases of matter

Take a material at the lowest temperature, with a gap: a definite amount of energy is needed to excite it. Two such systems are in the same *phase* if one can be changed into the other without closing the gap. A phase is *invertible* if there is another one that cancels it when the two are put on top of each other. Invertible phases form a group. Which group?

At long distances such a system should be described by a very simple field theory. In spacetime dimension $n$ it attaches to every closed manifold of dimension $n$ a complex number of absolute value 1, and the number changes only in a controlled way when the manifold is changed by a [bordism](/notes/exotic-spheres/). So the phases are, roughly, the characters of a bordism group. Freed and Hopkins made this precise. Let $MTH$ be the bordism spectrum for manifolds with the symmetry $H$ of the system, and $I\mathbb{Z}$ the *Anderson dual* of the sphere, a spectrum that turns homotopy groups into their duals.

- **Theorem** [@FreedHopkins2021, Theorem 1.1, p. 4]: the deformation classes of reflection positive, invertible, topological theories of dimension $n$ are the torsion subgroup of $[MTH,\Sigma^{n+1}I\mathbb{Z}]$.
- **Conjecture** [@FreedHopkins2021, Conjecture 8.37, p. 69]: without the word *topological* one gets the whole group.
- That a real material is described by such a theory is an assumption of physics.

The group can be computed from an exact sequence [@FreedHopkins2021, (5.17), p. 36]:

$$
0\to\operatorname{Ext}(\pi_nMTH,\mathbb{Z})\to[MTH,\Sigma^{n+1}I\mathbb{Z}]\to\operatorname{Hom}(\pi_{n+1}MTH,\mathbb{Z})\to0.
$$

A finite group in dimension $n$ gives a phase in dimension $n$, and a group $\mathbb{Z}$ gives one in the dimension below. For systems of fermions there are three basic cases: no further symmetry (Spin), and two kinds of symmetry under the reversal of time (Pin$^+$ and Pin$^-$). The bordism groups are [@FreedHopkins2021, Theorem 9.79, p. 91]:

| dimension | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|---|---|
| Spin | $\mathbb{Z}$ | $\mathbb{Z}/2$ | $\mathbb{Z}/2$ | $0$ | $\mathbb{Z}$ | $0$ | $0$ |
| Pin$^+$ | $\mathbb{Z}/2$ | $0$ | $\mathbb{Z}/2$ | $\mathbb{Z}/2$ | $\mathbb{Z}/16$ | $0$ | $0$ |
| Pin$^-$ | $\mathbb{Z}/2$ | $\mathbb{Z}/2$ | $\mathbb{Z}/8$ | $0$ | $0$ | $0$ | $\mathbb{Z}/16$ |

and from them the phases [@FreedHopkins2021, Corollaries 9.81, 9.83 and 9.85, pp. 91–92]:

| spacetime dimension $n$ | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---|---|---|---|---|---|
| phases, Spin | $0$ | $\mathbb{Z}/2$ | $\mathbb{Z}/2$ | $\mathbb{Z}$ | $0$ | $0$ |
| phases, Pin$^+$ | $\mathbb{Z}/2$ | $0$ | $\mathbb{Z}/2$ | $\mathbb{Z}/2$ | $\mathbb{Z}/16$ | $0$ |
| phases, Pin$^-$ | $\mathbb{Z}/2$ | $\mathbb{Z}/2$ | $\mathbb{Z}/8$ | $0$ | $0$ | $0$ |

**Where are the stems?** In the first row the two groups $\mathbb{Z}/2$ are $\pi_1^s$ and $\pi_2^s$. The generators are the circle with the framing that turns once, which is $\eta$, and the torus $\eta^2$, product of two such circles. A phase of this kind notices whether a circle carries the twist $\eta$.

**Where does 16 come from?** Fermions that do not interact are classified by the groups of real K-theory, and for Pin$^+$ and $n=4$ this gives $\mathbb{Z}$: any number of copies of the basic system would be a phase of its own. Interactions change this. Sixteen copies can be deformed into the trivial system, and fewer cannot. In the same way $\mathbb{Z}$ becomes $\mathbb{Z}/8$ for Pin$^-$ and $n=2$. Physicists had found both numbers by other arguments. In homotopy theory they come from the map from bordism to real K-theory.

## A sphere with a whirl

The second example is about the third stem. In two dimensions there is a theory of a small string that moves on the sphere $S^3$, with a magnetic field of a certain kind, whose total flux is an integer $k$. The theory has supersymmetry, a symmetry between two kinds of particles. The question is whether supersymmetry survives or is broken by the dynamics.

Gaiotto, Johnson-Freyd and Witten argue as follows [@GaiottoJohnsonFreydWitten2019, pp. 6, 14 and 17].

- For $k=0$ supersymmetry should be broken. For every $k\neq0$ there is a natural candidate for the behaviour at long distances in which it survives. (Physical argument; they call it a conjecture.)
- If 24 divides $k$, the theory can be deformed into one with broken supersymmetry. (Physical argument.) The deformation uses a four-dimensional space whose boundary is $S^3$ with flux 24, a [K3 surface with a point removed](/notes/why-24/).
- If 24 does not divide $k$, there should be no such deformation. (Conjecture.) Stolz and Teichner proposed that every such theory has a class in the homotopy of topological modular forms, which no deformation changes. For the sphere with flux $k$ it is $k$ modulo 24.

The group $\pi_3\,\mathrm{tmf}=\mathbb{Z}/24$ is the third stem, and the sphere with flux $k$ is $k\nu$: the flux changes the framing of $S^3$. (This last identification is ours; the paper speaks only of modular forms.)

The authors remark that it is not at all obvious from physics why 24 should be special. In topology one has known it [since the 1950s](/notes/why-24/).

## What the two have in common

Both times a system is attached to a closed manifold with extra structure, and what survives all deformations is the class of the manifold up to bordism. By Pontryagin the stems are the bordism groups of manifolds with the most structure, a framing. Physical systems need less: spinors, or what a string needs. Therefore they see less of the stems, $\eta$ and $\eta^2$ in the first case and $\nu$ in the second. If the proposal of Stolz and Teichner is right, a string can see of the stems at most what is left of them in the homotopy of topological modular forms.
