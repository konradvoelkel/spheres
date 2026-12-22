// /tools/: the atlas's own program for Ext over ℂ, and the computational tools of others.
import { page } from "../frame.mjs";
import { LARGE } from "../ext.mjs";
import { effortTable, TOOLS } from "../efforts.mjs";

const FORK = "https://github.com/konradvoelkel/sseq/tree/c-motivic-nassau-gpu";
const SSEQ = "https://github.com/SpectralSequences/sseq";
const NASSAU = '<a href="https://arxiv.org/abs/1910.04063">arXiv 1910.04063</a>';

/** The atlas's fork of sseq (Konrad, 2026-12-22); the method in general is on /ext/. */
const OURS =
  '<h2 id="our-program">Our program: Ext over ℂ, split by weight, on a graphics card</h2>' +
  `<p>The atlas has <a href="${FORK}">a fork</a> of <a href="${SSEQ}">sseq</a> with one more program, <code>cmot</code>. It ` +
  "computes a minimal resolution over the ℂ-motivic Steenrod algebra at the prime 2, and from it Ext as a module over 𝔽₂[τ], with the " +
  `products with h₀, h₁, h₂, … <a href="${LARGE.path}">The large table</a>, up to stem + filtration ${LARGE.tmax}, comes from it. ` +
  '<a href="/ext/#method">How Ext is computed</a> in general is explained on the Ext page.</p>' +
  "<p>On one computer (8 processor cores, an RTX 4090) it takes about 75 seconds up to stem + filtration 132, the range of the machine " +
  "table of Isaksen, Wang and Xu, and somewhat more than an hour up to 202. It stores its state, so a longer run goes on from a " +
  `shorter one. <a href="${LARGE.path}#sources">What was checked</a> is said with the table.</p>` +
  '<h3 id="speedup">Why it is fast</h3><ol>' +
  "<li><strong>Nassau’s algorithm: few kernels.</strong> The usual way needs the kernel of the whole matrix in each degree. " +
  `Nassau (${NASSAU}, §2) takes a finite sub-Hopf algebra B and sorts the basis of the resolution by <em>signatures</em>, one for each ` +
  "basis element of B. If Ext over B vanishes in the right degrees, a kernel is needed only for signature zero, a small part. For " +
  "every other signature one solves a linear system, one after the other.</li>" +
  "<li><strong>First τ = 0, then the corrections.</strong> At τ = 0 the algorithm applies to the motivic algebra. The new maps then no " +
  "longer compose to zero over ℂ; the error is a sum of parts with τ, τ², … They are removed in this order, and each by the same " +
  `algorithm, again signature by signature. Nassau suggests this route in §7 of the same paper, with a grading that amounts to the weight.</li>` +
  "<li><strong>Split by weight.</strong> This is the step the fork adds. At τ = 0 the maps preserve the weight, and so do the signatures. So each matrix falls " +
  "into blocks, one for each weight, that can be reduced on their own. The work for a matrix grows roughly with the cube of its size, so " +
  "k blocks of equal size cost about k² times less than the whole. In a first version on one processor core, splitting only the " +
  "corrections brought the resolution at τ = 0 up to stem + filtration 100 from 19.5 to 11 seconds. The part of the error with τᵏ lies exactly k below the weight " +
  "of the generator, so each correction also needs one block only.</li>" +
  "<li><strong>One multiplication for everything.</strong> In suitable bases the product over ℂ has the same terms as the classical " +
  "one, and the power of τ at a term is the weight that is missing. So the program multiplies classically and reads τ off the " +
  "weights; the terms without missing weight are the product at τ = 0. Only one version of each map is stored.</li>" +
  "<li><strong>The graphics card.</strong> Most of the time goes into products in the Steenrod algebra, millions of them independent of " +
  "each other. They go to the card in large batches, and each map is sent once per batch and not once per product. The linear " +
  "algebra stays on the processor, where several degrees are computed at once: a place needs only the one before " +
  "it in the same filtration and the one below it in the same degree.</li></ol>" +
  '<h3 id="credits">Whose work it is</h3><p>The algorithm is Christian Nassau’s. The library is by Dexter Chua, Hood Chatham, Joey ' +
  "Beauvais-Feisthauer and others, and the multiplication on the card is Beauvais-Feisthauer’s, from " +
  `<a href="${SSEQ}/pull/271">a pull request</a> that was still open on 22 December 2026. The fork adds the split by weight, the corrections in τ on top of ` +
  "it, and the batches that share their maps. It is not a part of sseq itself. The code was written with Claude, like most of the atlas.</p>\n";

page("/tools/", {
  title: "Computational tools",
  description:
    "The atlas’s own program for Ext over ℂ on a graphics card and why it is fast; and the programs of others: what " +
    "each computes and how far it got.",
  body:
    '<h1>Computational tools</h1><p class="lede">Much of what is known about the stems was computed by machine: ' +
    "minimal resolutions and Ext groups, Adams differentials, effective homology. The atlas has " +
    '<a href="#our-program">a program of its own</a> for Ext over ℂ; <a href="#other-tools">the others</a> are listed below it.</p>\n' +
    `${OURS}<h2 id="other-tools">Other tools</h2><p>What these programs reached, where to find them, and which items of the ` +
    "atlas rest on them. A value computed by a program enters the atlas only through the publication that reports it.</p>\n" +
    `${effortTable(TOOLS, true)}`,
});
