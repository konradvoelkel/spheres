# Preprints

Papers that stand on their own and use the Lean proofs of this repository. They are not part of the atlas and not refereed.

| Paper | What it holds |
|---|---|
| Konrad Völkel, *The motivic cell structure of the split octonionic projective plane over the integers*: [PDF](split-octonionic-plane.pdf), [LaTeX](split-octonionic-plane.tex) | The split octonionic plane is the cofibre of the octonionic Hopf map, unstably and over every base scheme; the plane as $F_4/\operatorname{Spin}_9$; a second proof over perfect fields; Albert algebras over smooth affine varieties. Section 16 says which parts are proved in Lean. |

Claude (Anthropic) was used as a tool for the arguments, the text and the Lean code; the introduction of the paper says how.

The licences in [`LICENSE`](../LICENSE) and [`LICENSE-DATA.md`](../LICENSE-DATA.md) do not cover the files of the papers.

To build the PDF: `pdflatex split-octonionic-plane.tex`, three times.
