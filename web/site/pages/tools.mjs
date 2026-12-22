// /tools/: the atlas's own program for Ext over ℂ, and the computational tools of others.
import { page } from "../frame.mjs";
import { curves } from "../../lib/curves.mjs";
import { LARGE, TIMING } from "../ext.mjs";
import { effortTable, TOOLS } from "../efforts.mjs";

const FORK = "https://github.com/konradvoelkel/sseq/tree/c-motivic-nassau-gpu";
const SSEQ = "https://github.com/SpectralSequences/sseq";
const NASSAU = '<a href="https://arxiv.org/abs/1910.04063">arXiv 1910.04063</a>';

const column = (name) => TIMING.rows.map((r) => r[TIMING.columns.indexOf(name)]);
const stems = column("stem");
const degree = column("stem_plus_filtration");
const RUNS = [
  ["1 core", "c1", column("seconds_1_core_gpu")],
  ["2 cores", "c2", column("seconds_2_cores_gpu")],
  ["4 cores", "c4", column("seconds_4_cores_gpu")],
  ["8 cores", "c8", column("seconds_8_cores_gpu")],
  ["8 cores, no card", "cpu", column("seconds_8_cores_no_gpu")],
];
const RAM = column("ram_mib_8_cores_gpu");
const VRAM = column("gpu_mib_8_cores_gpu");
const sec = (x) => (x === null ? "–" : `${x < 10 ? x.toFixed(1) : Math.round(x)} s`);
const gib = (x) => `${(x / 1024).toFixed(1)} GB`;
const last = stems.length - 1;
const MID = degree.indexOf(75);
const memory = (title, ys) =>
  `<div><h4>${title}</h4>${curves({
    xs: stems,
    series: [{ name: gib(ys[last]), cls: "c8", ys: ys.map((y) => y / 1024) }],
    ticks: [
      [0, "0"],
      [1, "1 GB"],
      [2, "2 GB"],
      [3, "3 GB"],
    ],
    height: 220,
    tip: (i) => `stem ${stems[i]}: ${gib(ys[i])}`,
    label: `${title} against the stem: ${gib(ys[0])} at stem ${stems[0]}, ${gib(ys[last])} at stem ${stems[last]}`,
  })}</div>`;
/** What the program costs, measured (Konrad, 2026-12-22): data/ext/cmot-timing.json. */
const COST =
  `<h3 id="cost">What it costs, up to stem ${stems[last]}</h3><p>The time until the classical stems from 1 to n are complete, on one ` +
  `computer: a Ryzen 7 5700X with 8 cores and an RTX 4090. On all cores, stem ${stems[MID]} takes ${sec(RUNS[3][2][MID])} and stem ${stems[last]} ${sec(RUNS[3][2][last])}; on one core ` +
  `stem ${stems[last]} takes ${sec(RUNS[0][2][last])}. The computation is the one over ℂ. There the classes reach higher filtrations, so ` +
  `at the end only the stems to ${Math.floor(degree[last] / 2)} are complete over ℂ.</p>` +
  '<h4>Time, logarithmic scale</h4>' +
  curves({
    xs: stems,
    series: RUNS.map(([name, cls, ys]) => ({ name, cls, ys })),
    ticks: [
      [0.1, "0.1 s"],
      [1, "1 s"],
      [10, "10 s"],
      [60, "1 min"],
      [300, "5 min"],
    ],
    log: true,
    height: 320,
    tip: (i) => `stem ${stems[i]} (stem + filtration ${degree[i]}): ${RUNS.map(([name, , ys]) => `${name} ${sec(ys[i])}`).join("; ")}`,
    label: `Time against the stem for 1, 2, 4 and 8 cores with the graphics card and 8 cores without it; the numbers are in the table below`,
  }) +
  `<div class="curve-panels">${memory("RAM, 8 cores", RAM)}${memory("Memory of the graphics card, 8 cores", VRAM)}</div>` +
  "<p>In the first second the program prepares the card, so without it the low stems are faster. From 4 to 8 cores little is gained. " +
  "Up to eight degrees are computed at once, so the curves have steps, and they flatten at the end because nothing beyond was asked for. Without the card the products run on one processor thread only, so that curve says what this program does, not what a " +
  "processor could do.</p>" +
  `<details><summary>The numbers</summary><div class="tablewrap"><table class="pg-numbers"><thead><tr><th scope="col">Stem</th><th scope="col">Stem + filtration</th>${RUNS.map(([name]) => `<th scope="col">${name}</th>`).join("")}` +
  '<th scope="col">RAM</th><th scope="col">Card</th></tr></thead><tbody>' +
  stems
    .flatMap((n, i) =>
      Math.floor(degree[i] / 10) === Math.floor((degree[i - 1] ?? 0) / 10) && i !== last
        ? []
        : [
            `<tr><th scope="row">${n}</th><td>${degree[i]}</td>${RUNS.map(([, , ys]) => `<td>${sec(ys[i])}</td>`).join("")}<td>${gib(RAM[i])}</td><td>${gib(VRAM[i])}</td></tr>`,
          ],
    )
    .join("") +
  '</tbody></table></div><p class="legend">Every run was made twice from the start; the times are means. The points are the degrees the program reports. RAM is the program’s own data, without the ' +
  'file cache. Both memories are peaks, with the degrees already begun beyond the stem. <a href="/data/ext/cmot-timing.json" download>All points and the ' +
  "method [JSON]</a></p></details>";

/** The atlas's fork of sseq (Konrad, 2026-12-22); the method in general is on /ext/. */
const OURS =
  '<h2 id="our-program">Our program: Ext over ℂ, split by weight, on a graphics card</h2>' +
  `<p>The atlas has <a href="${FORK}">a fork</a> of <a href="${SSEQ}">sseq</a> with one more program, <code>cmot</code>. It ` +
  "computes a minimal resolution over the ℂ-motivic Steenrod algebra at the prime 2, and from it Ext as a module over 𝔽₂[τ], with the " +
  `products with h₀, h₁, h₂, … <a href="${LARGE.path}">The large table</a>, up to stem + filtration ${LARGE.tmax}, comes from it. ` +
  '<a href="/ext/#method">How Ext is computed</a> in general is explained on the Ext page.</p>' +
  `<p>On one computer (8 processor cores, an RTX 4090) it takes about ${Math.round(RUNS[3][2][degree.indexOf(132)])} seconds up to stem + filtration 132, the range of the machine ` +
  "table of Isaksen, Wang and Xu, somewhat more than an hour up to 202, and about nine hours up to 231, with some pauses. It stores its state, so a longer run goes on from a " +
  `shorter one. <a href="${LARGE.path}#sources">What was checked</a> is said with the table.</p>` +
  `${COST}<h3 id="speedup">Why it is fast</h3><ol>` +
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
