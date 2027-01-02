# Notes

Open plans, ideas, and notes about the programs and the Lean side. The proofs of our own values are in [`proofs/`](../proofs/README.md): those stay. A note here is deleted when it is done; what is still needed moves to
[`SPEC.md`](../SPEC.md), [`docs/DECISIONS.md`](../docs/DECISIONS.md) or [`TODO.md`](../TODO.md) first. Deleted notes are in git. A new note gets a line here.

"Ours" in a note means: our own argument, which nobody has refereed.

## Our programs

How each table was made, with commands: [`data/ext/README.md`](../data/ext/README.md).

| Note | What it holds |
|---|---|
| [`stems-beyond-90.md`](stems-beyond-90.md) | the plan of the computation beyond stem 90, and which factor of 2 is open in which stem |
| [`stem-95-cofibres-of-4-and-8.md`](stem-95-cofibres-of-4-and-8.md) | why the cofibres of 4 and 8 do not decide the group in stem 95 |
| [`stem-95-theta5-cofibre.md`](stem-95-theta5-cofibre.md) | stem 95: $\eta q\theta_5$ is in filtration 16 or more, and why $Q(3)$ very likely sees nothing; no value decided |
| [`stems-procedure.md`](stems-procedure.md) | from Ext to the stems: which arguments are rules that a program can apply |
| [`stem-95-matric-bracket.md`](stem-95-matric-bracket.md) | stem 95: $4\nu=\eta^3$ with $d_5(g_3)$; the bracket gives at most $b$, and $4c$ is $\eta^2u$ up to $b$; open are one $d_5$ in $C\eta$ and, if it is 0, two places in filtration 16 or more; the $d_5$ is one that the engine on $S$, $S/2$, $C\eta$ and a third complex does not decide; also $4c=\nu_4\,y$ with $y$ on $h_3^2h_6$, and why the search for a second description stops |
| [`stem-95-kahn-priddy.md`](stem-95-kahn-priddy.md) | stem 95 lifted to $\mathbb{RP}^\infty$: nothing decided, and not worth building; $4c\ne0$ follows if two classes there, $e_2[15]$ and $v_{266}$, are no permanent cycles; a ranked list of other computations for $4c$ |
| [`stem-95-real-bordism.md`](stem-95-real-bordism.md) | stem 95 in the spectra of the Kervaire invariant problem: $4c\mapsto0$ in $\Omega$ and in $E_h^{hG}$ for every height $h$ not divisible by 8, so they cannot show $4c\ne0$ |
| [`verified-programs.md`](verified-programs.md) | what the claims of our three programs rest on, what Lean has checked; §7 proposes the next steps |

## Lean

| Note | What it holds |
|---|---|
| [`lean-plan.md`](lean-plan.md) | the plan: what is proved, what comes next and in which order, what is missing in the libraries |
| [`derivation-certificates.md`](derivation-certificates.md) | derived values as certificates that Lean checks: the kinds, counted, what each needs, the first one (built), and the order of the others |
| [`lean-missing-statements.md`](lean-missing-statements.md) | the items without a Lean statement: eleven packages in order, and what stays without |
| [`motivic-cohomology-sheaves.md`](motivic-cohomology-sheaves.md) | three possible Lean definitions of the motivic cohomology sheaves, and why the atlas uses Grayson's |
| [`conditional-stems.md`](conditional-stems.md) | stable stems from named hypotheses that are not proved in Lean: what this gives; all stems up to 98 and 101, 102, 104 to 106, 108 to 110, 123 and 124 (nine of them only at 2, up to two to five groups), and bounds for the orders at 2 to 127; a first test on six unstable groups; no stem is proved |
| [`conditional-stems-plan.md`](conditional-stems-plan.md) | packages for more of it; A to F and I are built, the rest is proposed |
| [`conditional-three-primary.csv`](conditional-three-primary.csv) | the differentials at 3 in the stems 108 to 159 that the conditional theorem uses, each with a reason and a source; read by `scripts/conditional_three.py` |
| [`conditional-inputs.md`](conditional-inputs.md) | the hypotheses of these theorems as cards, with sources and the result of a reading by a fresh agent; written by a script from `conditional-inputs.yaml` |
| [`steinberg-relation.md`](steinberg-relation.md) | the Steinberg relation in motivic homotopy (Hu–Kriz, Hoyois): a proof from Zariski gluing and $\mathbb A^1$-invariance, in Lean for all pointed fibrant spaces over a quasi-compact separated base; with it the suspended map is null and $[a][1-a]=0$; open: the comparison of the fibrant spaces with the literature |
| [`lean-octonionic-plane-quotient.md`](lean-octonionic-plane-quotient.md) | the split octonionic plane is $F_4/\operatorname{Spin}_9$ in Lean, for $F_4$ the automorphisms of the split Albert algebra, which is the Chevalley group; what is missing: connected fibres and the fibre sequence |
| [`lean-upstream.md`](lean-upstream.md) | files prepared for mathlib and TauCeti, and how TauCeti takes work |
| [`lean-weaker-statements.md`](lean-weaker-statements.md) | statements that say less than their item; §3 is a proposal |
| [`lean-k-theory-sheaves.md`](lean-k-theory-sheaves.md) | why the K-theory sheaves are defined as they are |
| [`roadmaps/`](roadmaps/) | a draft roadmap for TauCeti on Milnor–Witt K-theory |

## Open plans

| Note | What it holds |
|---|---|
| [`how-known.md`](how-known.md) | which values rest on a computer calculation: what the data tell, the classes of `/how-known/`, and what is still not recorded |
| [`ext-and-spectra-plan.md`](ext-and-spectra-plan.md) | Ext, named elements and other spectra: decisions, reasons, what is open |
| [`spectra-reading.md`](spectra-reading.md) | what was read for the atlases of spectra, with locators |
| [`several-spectra-plan.md`](several-spectra-plan.md) | the general engine for several spectra: stages 0 to 3 built and the reference, the cofibre of σ measured (§12) |
| [`motivic-groups.md`](motivic-groups.md) | the split groups as motivic spaces: why these, why no value over $\operatorname{Spec}\mathbb{Z}$; open values |
| [`homogeneous-spaces-plan.md`](homogeneous-spaces-plan.md) | homogeneous and spherical spaces, from Stiefel varieties to affine Grassmannians: four programmes, with the literature |
| [`leads-pipeline.md`](leads-pipeline.md) | from new preprints to pull requests; the first stage runs on the server |
| [`history-lens.md`](history-lens.md) | the history essay: its point of view and what it leaves out |
| [`morava-ideas.md`](morava-ideas.md) | ideas for the atlas from the works of Jack Morava; 1 to 4 are built, 5 to 8 undecided |
| [`morava-bibliography.md`](morava-bibliography.md) | the works of Jack Morava, with what was obtained and read |
| [`adams-ideas.md`](adams-ideas.md) | ideas for the atlas from the works of J. F. Adams; 1 to 5 are built, 6 to 8 undecided |
| [`adams-bibliography.md`](adams-bibliography.md) | the works of J. F. Adams, with what was obtained and read |
| [`sullivan-ideas.md`](sullivan-ideas.md) | ideas for the atlas from the works of Dennis Sullivan; 1 to 5 are built, 6 to 8 undecided |
| [`sullivan-bibliography.md`](sullivan-bibliography.md) | the works of Dennis Sullivan, with what was obtained and read |
| [`toda-ideas.md`](toda-ideas.md) | ideas for the atlas from the works of Hirosi Toda; all eight built, 1 in the stems 1 to 7 |
| [`toda-bibliography.md`](toda-bibliography.md) | the works of Hirosi Toda, with what was obtained and read |
| [`cohen-ideas.md`](cohen-ideas.md) | ideas for the atlas from the works of Frederick R. Cohen; all eight built |
| [`cohen-bibliography.md`](cohen-bibliography.md) | the works of Frederick R. Cohen, with what was obtained and read |
| [`mahowald-ideas.md`](mahowald-ideas.md) | ideas for the atlas from the works of Mark Mahowald; 1 to 4 are built, 5 to 9 undecided |
| [`mahowald-bibliography.md`](mahowald-bibliography.md) | the works of Mark Mahowald, with what was obtained and read |
| [`snaith-ideas.md`](snaith-ideas.md) | ideas for the atlas from the works of Victor Snaith; 1 to 4 are built, 5 to 8 undecided |
| [`snaith-bibliography.md`](snaith-bibliography.md) | the works of Victor Snaith, with what was obtained and read |
| [`voevodsky-ideas.md`](voevodsky-ideas.md) | ideas for the atlas from the works of Vladimir Voevodsky; 1 to 8 are built, 9 to 11 undecided |
| [`voevodsky-bibliography.md`](voevodsky-bibliography.md) | the works of Vladimir Voevodsky, with what was obtained and read |
| [`tomdieck-ideas.md`](tomdieck-ideas.md) | ideas for the atlas from the works of Tammo tom Dieck; 1 to 5 are built, 6 to 11 undecided |
| [`tomdieck-bibliography.md`](tomdieck-bibliography.md) | the works of Tammo tom Dieck, with what was obtained and read |
| [`araki-ideas.md`](araki-ideas.md) | ideas for the atlas from the works of Shôrô Araki; 1 to 4 are built, 5 to 9 undecided |
| [`araki-bibliography.md`](araki-bibliography.md) | the works of Shôrô Araki, with what was obtained and read |
| [`segal-ideas.md`](segal-ideas.md) | ideas for the atlas from the works of Graeme Segal; 1 to 4 are built, 5 to 7 undecided |
| [`segal-bibliography.md`](segal-bibliography.md) | the works of Graeme Segal, with what was obtained and read |
| [`waldhausen-ideas.md`](waldhausen-ideas.md) | ideas for the atlas from the works of Friedhelm Waldhausen; 1 to 6 are built, the rest undecided |
| [`waldhausen-bibliography.md`](waldhausen-bibliography.md) | the works of Friedhelm Waldhausen, with what was obtained and read |
| [`schwede-ideas.md`](schwede-ideas.md) | ideas for the atlas from the works of Stefan Schwede; 1 to 3 are built, 4 to 9 undecided |
| [`schwede-bibliography.md`](schwede-bibliography.md) | the works of Stefan Schwede, with what was obtained and read |
| [`kuhn-ideas.md`](kuhn-ideas.md) | ideas for the atlas from the works of Nicholas J. Kuhn; 1 to 6 are built, 7 to 11 undecided |
| [`kuhn-bibliography.md`](kuhn-bibliography.md) | the works of Nicholas J. Kuhn, with what was obtained and read |
| [`hopf-ideas.md`](hopf-ideas.md) | ideas for the atlas from the early works of Heinz Hopf; 1 to 5 are built, 6 to 8 undecided |
| [`hopf-bibliography.md`](hopf-bibliography.md) | the works of Heinz Hopf, with what was obtained and read |
| [`physics-ideas.md`](physics-ideas.md) | ideas for the atlas from papers in mathematical physics; 1 and 2 are built, 3 to 6 undecided |
| [`four-manifolds-ideas.md`](four-manifolds-ideas.md) | ideas for the atlas from papers on four-manifolds and knots; 1 to 5 are built, 6 to 9 undecided |
| [`motivic-chromatic-ideas.md`](motivic-chromatic-ideas.md) | ideas for the atlas from recent motivic and chromatic papers; 1 to 6 are built, 7 to 16 undecided |
| [`motivic-tasters-ideas.md`](motivic-tasters-ideas.md) | ideas for the atlas from fifty papers by fourteen authors in motivic homotopy theory; fourteen, all built |
| [`greenlees-ideas.md`](greenlees-ideas.md) | ideas for the atlas from the works of John Greenlees, Daniel Dugger and Michael Hill; 1 to 6 are built, 7 to 12 undecided |
| [`greenlees-bibliography.md`](greenlees-bibliography.md) | the works of John Greenlees, with what was obtained and read |
| [`balmer-ideas.md`](balmer-ideas.md) | ideas for the atlas from the works of Paul Balmer, Neil Strickland, Oscar Randal-Williams and Tyler Lawson; 1 to 7 are built, 8 to 15 undecided |
| [`balmer-bibliography.md`](balmer-bibliography.md) | the works of Paul Balmer, with what was obtained and read |
| [`burklund-ideas.md`](burklund-ideas.md) | ideas for the atlas from the works of Robert Burklund, Andrew Senger, Gregory Arone, Stephan Stolz, Markus Szymik, Gerd Laures and Vigleik Angeltveit; 1 to 8 are built, 9 to 15 undecided |
| [`burklund-bibliography.md`](burklund-bibliography.md) | the works of Robert Burklund, with what was obtained and read |
| [`crowley-ideas.md`](crowley-ideas.md) | ideas for the atlas from the works of Diarmuid Crowley, Manuel Krannich, Søren Galatius and Akhil Mathew; 1 to 7 are built, 8 to 12 undecided |
| [`crowley-bibliography.md`](crowley-bibliography.md) | the works of Diarmuid Crowley, with what was obtained and read |
| [`golasinski-ideas.md`](golasinski-ideas.md) | ideas for the atlas from the works of Marek Golasiński and Juno Mukai; 1 to 3 are built, 4 to 6 undecided |
| [`golasinski-bibliography.md`](golasinski-bibliography.md) | the works of Marek Golasiński and Juno Mukai, with what was obtained and read |
| [`theriault-ideas.md`](theriault-ideas.md) | ideas for the atlas from the works of Stephen Theriault and Brayton Gray; 1 to 4 are built, 5 to 9 undecided |
| [`theriault-bibliography.md`](theriault-bibliography.md) | the works of Stephen Theriault and Brayton Gray, with what was obtained and read |
| [`rezk-ideas.md`](rezk-ideas.md) | ideas for the atlas from the works of Charles Rezk; 1 and 2 are built, 3 to 5 undecided |
| [`rezk-bibliography.md`](rezk-bibliography.md) | the works of Charles Rezk, with what was obtained and read |
| [`wu-ideas.md`](wu-ideas.md) | ideas for the atlas from the works of Jie Wu and Roman Mikhailov; 1 to 5 are built, 6 to 9 undecided |
| [`wu-bibliography.md`](wu-bibliography.md) | the works of Jie Wu and Roman Mikhailov, with what was obtained and read |
| [`crabb-ideas.md`](crabb-ideas.md) | ideas for the atlas from the works of Michael Crabb; 1 and 2 are built, 3 to 6 undecided |
| [`crabb-bibliography.md`](crabb-bibliography.md) | the works of Michael Crabb, with what was obtained and read |
| [`kervaire-ideas.md`](kervaire-ideas.md) | ideas for the atlas from the works of Michel Kervaire; 1 is built, 2 to 4 undecided |
| [`kervaire-bibliography.md`](kervaire-bibliography.md) | the works of Michel Kervaire, with what was obtained and read |
| [`milnor-ideas.md`](milnor-ideas.md) | ideas for the atlas from the works of John Milnor; 1 is built, 2 to 5 undecided |
| [`milnor-bibliography.md`](milnor-bibliography.md) | the works of John Milnor, with what was obtained and read |
| [`bruner-ideas.md`](bruner-ideas.md) | ideas for the atlas from the works of Robert R. Bruner; 1 to 4 are built, 5 to 9 undecided |
| [`bruner-bibliography.md`](bruner-bibliography.md) | the works of Robert R. Bruner, with what was obtained and read |
| [`baues-ideas.md`](baues-ideas.md) | ideas for the atlas from the works of Hans-Joachim Baues; 1 to 3 are built, 4 to 8 undecided |
| [`baues-bibliography.md`](baues-bibliography.md) | the works of Hans-Joachim Baues, with what was obtained and read |
| [`davis-ideas.md`](davis-ideas.md) | ideas for the atlas from the works of Donald M. Davis; 1 to 5 are built, 6 to 10 undecided |
| [`davis-bibliography.md`](davis-bibliography.md) | the works of Donald M. Davis, with what was obtained and read |
| [`behrens-ideas.md`](behrens-ideas.md) | ideas for the atlas from the works of Mark Behrens; 1 to 3 are built, 4 to 9 undecided |
| [`behrens-bibliography.md`](behrens-bibliography.md) | the works of Mark Behrens, with what was obtained and read |
| [`suslin-ideas.md`](suslin-ideas.md) | ideas for the atlas from the works of Andrei Suslin; 1 to 9 are built, 10 and 11 undecided |
| [`suslin-bibliography.md`](suslin-bibliography.md) | the works of Andrei Suslin, with what was obtained and read |
| [`james-ideas.md`](james-ideas.md) | ideas for the atlas from the works of Ioan James; all nine are built |
| [`james-bibliography.md`](james-bibliography.md) | the works of Ioan James, with what was obtained and read |
| [`quillen-ideas.md`](quillen-ideas.md) | ideas for the atlas from the works of Daniel Quillen; all nine are built |
| [`quillen-bibliography.md`](quillen-bibliography.md) | the works of Daniel Quillen, with what was obtained and read |
| [`miller-ideas.md`](miller-ideas.md) | ideas for the atlas from the works of Haynes Miller; ten, of which 1 to 7 are built |
| [`miller-bibliography.md`](miller-bibliography.md) | the works of Haynes Miller, with what was obtained and read |
| [`site-wishes.md`](site-wishes.md) | wishes for the site that nobody misses, to strike or take up |
| [`visualization-ideas.md`](visualization-ideas.md) | interactive pictures, undecided |
| [`llm-benchmark.md`](llm-benchmark.md) | the atlas as a benchmark for language models, a proposal |
| [`fast-ci.md`](fast-ci.md) | how the CI is cut into jobs and why; what was refused |
| [`spec-reorganization.md`](spec-reorganization.md) | the chapters of `SPEC.md` for `v1.0.0`, and where each section goes; what is left is the new wording, a chapter at a time |
| [`literature/README.md`](literature/README.md) | runbook of the literature campaign; its data are local and not in git |
