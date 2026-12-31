// /tools/: the atlas's own programs; /tools/speed/: what they cost and why cmot is fast (SPEC §9.15); /tools/others/: the
// computational tools of others.
import { esc, inline } from "../../lib/md.mjs";
import { REPO } from "../config.mjs";
import { page, subnav } from "../frame.mjs";
import { plural } from "../text.mjs";
import { curves } from "../../lib/curves.mjs";
import { BOUND_STEMS, LARGE, NOVIKOV_TIMING, ODD, TIMING } from "../ext.mjs";
import { effortsChecked, effortTable, TOOL_GROUPS, TOOLS } from "../efforts.mjs";
import { effortUrl } from "../links.mjs";

const FORK = "https://github.com/konradvoelkel/sseq";
const SSEQ = "https://github.com/SpectralSequences/sseq";
const SPEED = "/tools/speed/";
const NASSAU = '<a href="https://arxiv.org/abs/1910.04063">arXiv 1910.04063</a>';

const column = (name) => TIMING.rows.map((r) => r[TIMING.columns.indexOf(name)]);
const stems = column("stem");
const degree = column("stem_plus_filtration");
// The runs to 151, to 200 and to 205 are three experiments (the file's `method`): the target decides how much is prepared at the start,
// and the run to 205 is with a later version of the program.
/** The long runs, each made once: the degree it was set to, and its columns. */
const long = (name, target, key) => ({
  name,
  target,
  time: column(`seconds_${key}_gpu_target_${target}`),
  ram: column(`ram_mib_${key}_gpu_target_${target}`),
  vram: column(`gpu_mib_${key}_gpu_target_${target}`),
});
const RUN8 = long("8 cores", 200, "8_cores");
const RUN16 = long("16 threads", 205, "16_threads");
const RUNS = [RUN16, RUN8];
const { time: T16, ram: RAM, vram: VRAM } = RUN16;
const T8 = RUN8.time;
const SHORT = [
  ["1 core", column("seconds_1_core_gpu")],
  ["2 cores", column("seconds_2_cores_gpu")],
  ["4 cores", column("seconds_4_cores_gpu")],
  ["8 cores", column("seconds_8_cores_gpu")],
  ["8 cores, no GPU", column("seconds_8_cores_no_gpu")],
];
const ONE = SHORT[0][1];
const sec = (x) => (x === null ? "–" : `${x < 10 ? x.toFixed(1) : Math.round(x)} s`);
const time = (x) => (x < 120 ? sec(x) : `${Math.round(x / 60)} minutes`);
const gib = (x) => (x === null ? "–" : `${(x / 1024).toFixed(1)} GB`);
const last = stems.length - 1;
const end = (ys) => ys.findLastIndex((y) => y !== null);
const LAST8 = end(T8);
const MID = stems.indexOf(100);
/** Time and memory in one chart (Konrad, 2026-12-22): a logarithmic axis that carries minutes and gigabytes. */
const minutes = (ys) => ys.map((y) => (y === null ? null : y / 60));
const SHOWN = [
  ["1 core", "c1", minutes(ONE)],
  ["8 cores", "c4", minutes(T8)],
  ["16 threads", "c8", minutes(T16)],
  ["RAM (CPU)", "mem", RAM.map((y) => y / 1024)],
  ["RAM (GPU)", "vmem", VRAM.map((y) => (y ? y / 1024 : null))],
];
/** The last classical stem that is complete at a stem + filtration, and how far the run would get (extrapolated from the run on 16 threads). */
const classicalTo = (t) => Math.floor((2 * t - 2) / 3);
const REACH = [
  ["12 hours", 250],
  ["1 day", 260],
  ["1 week", 290],
];
/** What the program costs, measured (Konrad, 2026-12-22): data/ext/cmot-timing.json. */
const COST =
  `<h2 id="cost">What cmot costs, up to stem ${stems[last]}</h2><p>The time until the classical stems from 1 to n are complete, on one ` +
  `computer: a Ryzen 7 5700X with 8 cores and an RTX 4090. On all 16 threads of its cores, stem ${stems[MID]} takes ${time(T16[MID])} and stem ${stems[last]} takes ${time(T16[last])}, ` +
  `with ${gib(RAM[last])} of RAM (CPU) and ${gib(VRAM[last])} of RAM (GPU). The computation is the one over ℂ. There the classes reach higher filtrations, so ` +
  `at the end only the stems to ${Math.floor(degree[last] / 2)} are complete over ℂ.</p>` +
  "<h3>Time and memory</h3>" +
  '<p class="legend">Times in minutes, memory in gigabytes, on the same logarithmic scale. Memory is that of the run on 16 threads: ' +
  "RAM (CPU), dashed, is the program’s own data in main memory; RAM (GPU), dotted, is what it uses on the graphics card.</p>" +
  curves({
    xs: stems,
    series: SHOWN.map(([name, cls, ys]) => ({ name, cls, ys })),
    ticks: [
      [0.01, "0.01"],
      [0.1, "0.1"],
      [1, "1"],
      [10, "10"],
      [100, "100"],
    ],
    log: true,
    height: 340,
    tip: (i) =>
      `stem ${stems[i]} (stem + filtration ${degree[i]}): ${ONE[i] === null ? "" : `one core ${time(ONE[i])}, `}${T8[i] === null ? "" : `8 cores ${time(T8[i])}, `}16 threads ${time(T16[i])}, ` +
      `RAM (CPU) ${gib(RAM[i])}, RAM (GPU) ${gib(VRAM[i])}`,
    label:
      `The cost against the stem: the time on one core, on 8 cores and on 16 threads, in minutes, and beside them RAM (CPU) and RAM (GPU), ` +
      `in gigabytes. At stem ${stems[last]} they are ${time(T16[last])} on 16 threads, ${gib(RAM[last])} and ${gib(VRAM[last])}. ` +
      `One core was measured to stem ${stems[end(ONE)]} only, 8 cores with one thread each to stem ${stems[LAST8]}.`,
  }) +
  `<p>The runs are not entirely comparable: their targets differ (stem + filtration ${RUN16.target} on 16 threads, ${RUN8.target} on 8 cores), the versions of the program differ ` +
  "slightly, and other programs ran on the machine during the run on 8 cores. The run on 16 threads is the one to go by: it has the more recent version and was not disturbed.</p>" +
  "<p><strong>How far would it get?</strong> At the end of that run the time doubled about every 11 degrees of stem + filtration. If that goes on, the same machine gets in</p><ul>" +
  REACH.map(
    ([time, t]) =>
      `<li><strong>${time}</strong> to stem + filtration about ${t}: stem ${classicalTo(t)}, over ℂ stem ${t / 2}</li>`,
  ).join("") +
  `</ul><p>This is a rough extrapolation, and in practice it takes longer. The one run that went further, in parts to ${LARGE.tmax}, would take about 33 hours by this rule, and it took about 70: ` +
  "with restarts, beside other programs, and up to 231 with an older version that needed more than an hour up to 202. The last part, from 252 on, took 41 hours in place of 22. 64 GB of RAM get in the way: " +
  "from about 250 on the program has to read its stored results from the disk, which is slower. And its own data reached 49 GB for a short time, with four degrees at once, in the degrees 264 to 267. " +
  "So 268 and 269 were computed two at once, with a peak of 38 GB, which is slower too. The 24 GB of the graphics card last longer. Beyond 280 the program itself would need a change. The graphics card is busy only " +
  "about a third of the time.</p>" +
  `<details><summary>The numbers</summary><div class="tablewrap"><table class="pg-numbers"><thead><tr><th scope="col" rowspan="2">Stem</th><th scope="col" rowspan="2">Stem + filtration</th>` +
  `${RUNS.map((r) => `<th scope="colgroup" colspan="3">${r.name}, set to ${r.target}</th>`).join("")}<th scope="colgroup" colspan="${SHORT.length}">Set to 151 (without the GPU: 120)</th></tr><tr>` +
  `${[...RUNS.flatMap(() => ["Time", "RAM (CPU)", "RAM (GPU)"]), ...SHORT.map((r) => r[0])].map((name) => `<th scope="col">${name}</th>`).join("")}</tr></thead><tbody>` +
  stems
    .flatMap((n, i) =>
      Math.floor(degree[i] / 10) === Math.floor((degree[i - 1] ?? 0) / 10) && i !== last && i !== LAST8 && n !== 100
        ? []
        : [
            `<tr><th scope="row">${n}</th><td>${degree[i]}</td>${RUNS.map((r) => `<td>${sec(r.time[i])}</td><td>${gib(r.ram[i])}</td><td>${gib(r.vram[i])}</td>`).join("")}` +
              `${SHORT.map(([, ys]) => `<td>${sec(ys[i])}</td>`).join("")}</tr>`,
          ],
    )
    .join("") +
  `</tbody></table></div><p class="legend">The runs to ${RUN8.target} and ${RUN16.target} were made once, the others twice, with the mean of the times. Without the GPU the products run on one processor thread only, so that column says what this program does, not what a ` +
  "processor could do. The points are the degrees the program reports. RAM (CPU) is the program’s own data, without the " +
  'file cache. Both memories are peaks, with the degrees already begun beyond the stem. <a href="/data/ext/cmot-timing.json" download>All points and the ' +
  "method [JSON]</a></p></details>";

/** The atlas's fork of sseq (Konrad, 2026-12-22); the method in general is on /ext/. */
const OURS =
  '<h2 id="our-program">Our program: Ext over ℂ, split by weight, on a graphics card</h2>' +
  `<p>The atlas has <a href="${FORK}">a fork</a> of <a href="${SSEQ}">sseq</a> with three more programs. The main one, <code>cmot</code>, ` +
  "computes a minimal resolution over the ℂ-motivic Steenrod algebra at the prime 2, and from it Ext as a module over 𝔽₂[τ], with the " +
  `products with h₀, h₁, h₂, … <a href="${LARGE.path}">The large table</a>, up to stem + filtration ${LARGE.tmax}, comes from it. ` +
  `From its result <code>cmot_tables</code> writes <a href="${FORK}/blob/master/ext/CMOT-TABLES.md">tables of Ext</a> of the sphere and of the cofibre of τ, with products and ` +
  "the maps between the two, and <code>cmot_products</code> computes single products and Massey products. " +
  `<a href="${FORK}#using-cmot">Its README</a> says how to install and use them, also without a graphics card. ` +
  '<a href="/ext/#method">How Ext is computed</a> in general is explained on the Ext page.</p>' +
  `<p>On one computer (8 processor cores, an RTX 4090) it takes about ${Math.round(SHORT[3][1][degree.indexOf(132)])} seconds up to stem + filtration 132, the range of the machine ` +
  `table of Isaksen, Wang and Xu, about ${Math.round(T16[last] / 60)} minutes up to ${degree[last]}. The large table comes from a run in parts to ${LARGE.tmax}: about nine hours to 231, ` +
  `with pauses and with an older, slower version, and about 60 more hours from there on. The program stores its state, so a longer run goes on from a ` +
  `shorter one. <a href="${LARGE.path}#sources">What was checked</a> is said with the table.</p>` +
  `<p><a href="${SPEED}">What it costs and why it is fast</a>: the measured times and memory for each stem, how far it would get, and the five steps ` +
  "that save the time.</p>\n" +
  '<h3 id="credits">Whose work it is</h3><p>The algorithm is Christian Nassau’s. The library is by Dexter Chua, Hood Chatham, Joey ' +
  "Beauvais-Feisthauer and others, and the multiplication on the card is Beauvais-Feisthauer’s, from " +
  `<a href="${SSEQ}/pull/271">a pull request</a> that was still open on 22 December 2026. The fork adds the split by weight, the corrections in τ on top of ` +
  "it, and the batches that share their maps. It is not a part of sseq itself. The code was written with Claude, like most of the atlas.</p>\n";
const SPEEDUP =
  `<h2 id="speedup">Why cmot is fast</h2><ol>` +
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
  "it in the same filtration and the one below it in the same degree.</li></ol>\n";

const ALGNOV = "https://github.com/konradvoelkel/algnov";
const arxiv = (id, text = `arXiv ${id}`) => `<a href="https://arxiv.org/abs/${id}">${text}</a>`;
/** What algnov costs, measured (Konrad, 2026-12-23): data/ext/algnov-timing.json; each stem is a run of its own. */
const [novStems, novRuns, novTime, novRam] = ["stem", "runs", "seconds_16_threads", "ram_mib_16_threads"].map((name) =>
  NOVIKOV_TIMING.rows.map((r) => r[NOVIKOV_TIMING.columns.indexOf(name)]),
);
const novLast = novStems.length - 1;
const novGib = (mib) => (mib < 1000 ? `${mib} MB` : gib(mib));
const NOVIKOV_COST =
  '<h2 id="novikov-cost">What algnov costs</h2>' +
  `<p>On all 16 threads of a Ryzen 7 5700X, without a GPU, stem ${novStems[novLast]} takes ${time(novTime[novLast])} and ${novGib(novRam[novLast])} of RAM. ` +
  "These are measurements of version <code>2a1295f</code> for s ≤ 40 and the differentials d<sub>r</sub> with r ≤ 14. Each point is a run of its own, from the start to " +
  "that stem: up to stem 100 the median of five runs, from stem 110 on a single run. The program does not use the graphics card at all; whether porting it to one would pay " +
  "has not been explored.</p>" +
  '<p class="legend">Time in minutes, memory in gigabytes, on the same logarithmic scale. RAM, dashed, is the peak of the whole program. The chart cannot be compared with ' +
  "the one of <code>cmot</code>: the two programs compute different things within different limits.</p>" +
  curves({
    xs: novStems,
    series: [
      { name: "time", cls: "c8", ys: minutes(novTime) },
      { name: "RAM", cls: "mem", ys: novRam.map((y) => y / 1024) },
    ],
    ticks: [
      [0.01, "0.01"],
      [0.1, "0.1"],
      [1, "1"],
      [10, "10"],
      [100, "100"],
    ],
    log: true,
    height: 300,
    from: novStems[0] - 10,
    dots: true,
    tip: (i) =>
      `stem ${novStems[i]}: ${time(novTime[i])}, RAM ${novGib(novRam[i])} (${novRuns[i] === 1 ? "one run" : `median of ${novRuns[i]} runs`})`,
    label:
      `The cost of algnov against the stem, from ${novStems[0]} to ${novStems[novLast]}: the time in minutes and RAM in gigabytes, on 16 threads. ` +
      `At stem ${novStems[novLast]} they are ${time(novTime[novLast])} and ${novGib(novRam[novLast])}.`,
  }) +
  '<details><summary>The numbers</summary><div class="tablewrap"><table class="pg-numbers"><thead><tr><th scope="col">Stem</th><th scope="col">Time</th>' +
  '<th scope="col">RAM</th><th scope="col">Runs</th></tr></thead><tbody>' +
  novStems
    .map(
      (n, i) =>
        `<tr><th scope="row">${n}</th><td>${sec(novTime[i])}</td><td>${novGib(novRam[i])}</td><td>${novRuns[i]}</td></tr>`,
    )
    .join("") +
  '</tbody></table></div><p class="legend"><a href="/data/ext/algnov-timing.json" download>The points and the method [JSON]</a></p></details>';
/** The program for the algebraic Novikov spectral sequence, a repository of its own (Konrad, 2026-12-22). */
const NOVIKOV =
  '<h2 id="algebraic-novikov">Our program: the algebraic Novikov spectral sequence with its differentials</h2>' +
  `<p><a href="${ALGNOV}"><code>algnov</code></a> computes E₂ and the differentials of the algebraic Novikov spectral sequence at the prime 2. ` +
  "This sequence converges to the E₂-page of the Adams–Novikov spectral sequence. By a theorem of Gheorghe, Wang and Xu " +
  `(${arxiv("1809.09290")}) it is also the ℂ-motivic Adams spectral sequence of the cofibre of τ. Its differentials say much about those of the ` +
  "sphere, and Isaksen, Wang and Xu computed the stable stems to dimension 90 with their help.</p>" +
  `<p><a href="${ALGNOV}/tree/main/data">Its table</a> goes to stem 180, for Adams–Novikov filtration s ≤ 40, with all differentials ` +
  "d₂ to d₁₅; the longest it found is a d₁₂. The table has the numbers of classes and differentials in each degree. " +
  "On request the program also writes the classes with names, their products with h₀, h₁, h₂, …, and each differential with its source and target; " +
  `<a href="${ALGNOV}#names-products-and-differentials-between-named-classes">its README</a> says how.</p>` +
  `<p><a href="/ext/large/#bounds">The bounds for the stems ${BOUND_STEMS[0]} to ${BOUND_STEMS[1]}</a> ` +
  "use the table, and many of them from stem 110 on rest on its differentials alone. " +
  "No group in the atlas rests on it.</p>" +
  `<p>On all 16 threads of a Ryzen 7 5700X, without a GPU, stem ${novStems[novLast]} takes ${time(novTime[novLast])} and ${novGib(novRam[novLast])} of RAM ` +
  `(<a href="${SPEED}#novikov-cost">time and memory for each stem</a>). The table to stem 180 took three hours and 46 GB, partly beside other programs.</p>` +
  '<h3 id="novikov-idea">How it works</h3><ol>' +
  "<li><strong>A small resolution first.</strong> Modulo the ideal I = (2, v₁, v₂, …), BP<sub>*</sub>BP becomes the dual Steenrod algebra " +
  "with degrees doubled. Over it a minimal resolution to stem 150 has only 1,052 generators.</li>" +
  "<li><strong>Lift it, one power of I at a time.</strong> Lifted to BP<sub>*</sub>BP, the maps no longer compose to zero. The error is removed " +
  "modulo I², then I³, and so on; each step solves one system over the small resolution for each monomial in 2, v₁, v₂, …</li>" +
  "<li><strong>Integers instead of polynomials.</strong> This is the step that is different here. Put q<sub>i</sub> = v<sub>i</sub>/2. In the " +
  "polynomials in the q<sub>i</sub> the power Iᵏ is what 2ᵏ divides, and the coefficients of the logarithm are generators too. " +
  "In terms of these the structure of BP<sub>*</sub>BP becomes trivial. So the program multiplies matrices of integers modulo 2ᴿ, and R binary digits " +
  "give exactly the differentials d<sub>r</sub> with r ≤ R.</li>" +
  "<li><strong>Read off the differentials.</strong> The primitives of the resolution, filtered by powers of I, are a complex of free modules. " +
  "The Curtis algorithm reduces it by leading terms, and each pair it finds is a differential.</li></ol>" +
  '<h3 id="novikov-checks">What was checked</h3><p>To stem 180, E₂ agrees in all 42,195 degrees that can be compared with what <a href="/ext/large/">the table of Ext ' +
  "over ℂ</a> gives, the cokernel and the kernel of τ; the two programs share no code. All 2,436 differentials in the machine table of Isaksen, Wang and " +
  `Xu (<a href="https://doi.org/10.5281/zenodo.6987227">Zenodo 6987227</a>) are found with the same length. That table ends at stem 120 and weight 61, so ` +
  "from stem 84 on ours has differentials that theirs lacks. To stem 80, for s ≤ 30, the list of differentials is complete; beyond, a d<sub>r</sub> with r > 15 is not excluded. " +
  "None of this is a proof in Lean, and no expert has reviewed the program.</p>" +
  '<h3 id="novikov-credits">Whose work it is</h3><p>The method is Guozhen Wang’s (<a href="https://doi.org/10.1007/s11401-021-0277-2">Computations of the ' +
  "Adams–Novikov E₂-term</a>, 2021): the filtration works on any resolution, so one can take a minimal one, lift it and apply the Curtis algorithm. " +
  '<a href="/tools/others/#effort-wang_minimal_resolution">Wang’s program</a> made the published tables. Removing the error step by step is what ' +
  `Christian Nassau proposed for the ℂ-motivic Steenrod algebra (${NASSAU}, §7). The code was written with Claude, without copying from either; ` +
  `<a href="${ALGNOV}#where-the-ideas-come-from">its README</a> says in detail where each idea comes from.</p>` +
  "\n";

// Anchors that stood on /tools/ until 2026-12-23 (assets/download.js); the README of cmot links /tools/#speedup.
const MOVED = ["speedup", "cost", "novikov-cost"].map((x) => [x, SPEED]);

/** The program for the odd primes (Konrad, 2026-12-23); its runs are in the tables themselves. */
const ODD_PRIMES =
  '<h2 id="odd-primes">Our program: Adams–Novikov E₂ pages at the odd primes</h2>' +
  "<p><code>oddnov</code> computes, at any odd prime p, the algebraic Novikov spectral sequence with its differentials, and from it the E₂-page of the " +
  "Adams–Novikov spectral sequence of the sphere: the groups Ext over BP<sub>*</sub>BP, and their products with p, with α₁, β₁ and any other chosen class. " +
  '<a href="/ext/odd/">The tables for the primes 3 to 23</a> come from it. It computes no Adams–Novikov differential, so it gives no stable stem. ' +
  'It is about 1,800 lines of Rust without dependencies: <a href="https://github.com/konradvoelkel/oddnov">github.com/konradvoelkel/oddnov</a>.</p>' +
  '<p><a href="/tools/speed/#odd-cost">What it costs</a>: time and memory of the run behind each table.</p>' +
  '<h3 id="odd-idea">How it works</h3><ol>' +
  "<li><strong>Few generators.</strong> In units of 2p − 2, the generators v₁, v₂, v₃ have the degrees 1, p + 1, p² + p + 1. So at large p a long range of stems needs only small " +
  "matrices.</li>" +
  '<li><strong>Integers, as in <a href="#novikov-idea"><code>algnov</code></a>.</strong> The program works with the coefficients ℓ₁, ℓ₂, … of the logarithm, modulo a power pᴿ. In these terms ' +
  "the structure of BP<sub>*</sub>BP is simple, and the power Iᵏ of the ideal I = (p, v₁, v₂, …) is what pᵏ divides.</li>" +
  "<li><strong>One pass.</strong> Modulo p, the matrix of the differential in each degree is that of a minimal resolution over BP<sub>*</sub>BP/I. So the program finds the small resolution, " +
  "its lift and the differentials together, one degree after the other. It never multiplies two elements of the Steenrod algebra.</li>" +
  "<li><strong>ℓ₁ is almost free.</strong> The right unit sends ℓ₁ to ℓ₁ + t₁. By the binomial formula the values on ℓ₁ᵃE follow from those on the monomials E without ℓ₁, and only " +
  "for these the right unit has to be expanded.</li>" +
  "<li><strong>Enough digits, or no answer.</strong> A differential d<sub>r</sub> is seen only if R is larger than r, and from t = p² + 3p + 1 on there are differentials of length p. " +
  "The program takes R ≥ 2p + 2 and stops if two classes are so far apart that it could have missed a differential between them.</li></ol>" +
  '<h3 id="odd-memory">Memory, not time, sets the limit</h3><p>From about p = 7 on a run fills the memory of the machine long before it has run for an hour: ' +
  "the time grows like the 7th to 9th power of the range, the memory like the 5th to 6th. So for the primes above 10 we changed the program to use less memory, at the price of more time. " +
  "The output stayed the same, byte for byte, in every case compared. The tables on the site for p = 7 and 13 were computed before these changes, the others with the first two of them.</p><ol>" +
  "<li><strong>One sweep over the degrees.</strong> A product into degree t needs only the degrees t, t − 1 and t − p. So the program goes through the degrees once and drops what is " +
  "older, keeping to the end only the values that define the resolution and the maps for the products. This alone takes about a third of the memory, with no extra time.</li>" +
  "<li><strong>Short numbers.</strong> The kept values are integers modulo pᴿ, which take 3 or 4 machine words at the larger primes. Most of them are divisible by a high power of p, and " +
  "p<sup>v</sup>w with w &lt; p<sup>R−v</sup> carries only R − v digits. So each is stored as v and the bytes of w, and the tables of them, most of whose rows are empty, as one block each. " +
  "This makes what is kept about 45% smaller; reading the numbers back costs some time.</li>" +
  "<li><strong>The products in two runs.</strong> The products with α₁ and with β₁ are computed in two separate runs. Each keeps the values of one map instead of two, and the run for " +
  "α₁ needs only one degree of the resolution beside them instead of p. With the short numbers this halves the peak (at p = 17, t ≤ 573: 416 MB instead of 792 MB), " +
  "for about 1.8 times the processor time; " +
  "the two outputs differ only in the lines of the products, and are joined.</li></ol>" +
  '<h3 id="odd-checks">What was checked</h3><p><a href="/ext/odd/#checks">The list</a> is on the page of the tables: theorems of Miller, Ravenel and Wilson and of Ravenel at every prime, the data of ' +
  "Belmont and Wang at 3, and the independent program <code>sseq</code>, which agrees in every place compared. The products and the group structure have no second " +
  "program behind them in the whole range. None of this is a proof in Lean, and no expert has reviewed the program.</p>" +
  '<h3 id="odd-credits">Whose work it is</h3><p>The method is that of <a href="#novikov-credits"><code>algnov</code></a>, and so Guozhen Wang’s. Eva Belmont and Wang ran his program at ' +
  `p = 3 before (<a href="https://github.com/ebelmont/ANSS_data">their data</a>, described by ${arxiv("2109.01059", "Belmont and Shimomura")}, §3). The one pass and the use of the binomial formula were found while writing this program; ` +
  "whether someone had them before was not searched. The code was written with Claude and shares none with the other programs.</p>\n";

/** The program for the unstable Adams spectral sequence, a folder of this repository (Konrad, 2026-12-28). */
const UNSTABLE_SOURCE = REPO
  ? `<a href="${esc(REPO)}/tree/main/programs/unadams"><code>programs/unadams</code></a>, with a README`
  : "<code>programs/unadams</code>";
const UNSTABLE =
  '<h2 id="unstable">Our program: the unstable Adams spectral sequence of all spheres</h2>' +
  "<p><code>unadams</code> computes the E₂-page of the unstable Adams spectral sequence at the prime 2 for all spheres at once. With it come the maps E, H and P of the algebraic " +
  'EHP sequence, which joins Sⁿ, Sⁿ⁺¹ and S²ⁿ⁺¹, and on request all compositions x∘y, for x on Sⁿ in stem s and y on Sⁿ⁺ˢ. <a href="#unstable-differentials">A second program</a> beside it finds ' +
  `Adams differentials from stable ones. Both are Rust without dependencies. The source is in the repository of the atlas: ${UNSTABLE_SOURCE}.</p>` +
  "<p>Up to stem + filtration 76, E₂ with the three maps takes 42 seconds and 0.4 GB of memory on an AMD Ryzen 7 5700X with 16 threads, without a graphics card; with all compositions it is 73 seconds and " +
  '2.6 GB. <a href="/tools/speed/#unstable-cost">More times</a>.</p>' +
  '<h3 id="unstable-idea">How it works</h3><ol>' +
  "<li><strong>One small resolution for each sphere.</strong> E₂ of Sⁿ is Ext in the category of unstable modules over the Steenrod algebra. The program computes a minimal resolution for each " +
  "sphere; its generators are a basis of E₂. The usual way, the algorithm of Curtis on the lambda algebra, has to carry long cycles along.</li>" +
  "<li><strong>One multiplication table for all of them.</strong> A free unstable module on a class of degree m is the Steenrod algebra without the Milnor basis elements of excess greater than m. With " +
  "the basis sorted by excess, all these modules read the same table and stop at different places in it.</li>" +
  "<li><strong>The maps are chain maps.</strong> They are stored by their values on generators, which is little. A matrix exists only while one place is computed, and all places with the same " +
  "stem + filtration are computed side by side.</li></ol>" +
  '<h3 id="unstable-differentials">The differentials</h3><p><code>unadams-pages</code> takes the stable Adams differentials of the sphere and of the mod 2 Moore spectrum that ' +
  '<a href="https://doi.org/10.5281/zenodo.14875701">Lin, Wang and Xu</a> published, and finds from them d₂ to d₈ on all spheres up to stem + filtration 76. It uses two rules: differentials commute with ' +
  "E, H, P and a map to the Moore spectrum, and the Leibniz rule holds for compositions. For each class it keeps the set of all values that its differential can still have, and the rules make these sets " +
  "smaller until nothing changes. What the rules do not decide stays open; longer differentials are not studied. The method is Baer’s. The 439 groups in the stems 33 to 50 that the atlas first concluded from Baer’s data hold on our pages too: our program finds 402 of them again, and for the other 37 the arguments carry over, since the two pages agree there.</p>" +
  '<h3 id="unstable-checks">What was checked</h3><p>Jake Baer published the same data up to stem + filtration 76 in 2026 ' +
  `(${arxiv("2609.23984")}, <a href="https://doi.org/10.5281/zenodo.22820890">Zenodo 22820890</a>), computed with the lambda algebra. The two programs choose different bases, so only what does not depend on a ` +
  "basis was compared:</p><ul>" +
  "<li>The dimensions, and the ranks of E, of its iterates, of H, of P and of HP, agree on S² to S⁷⁶ in all stems above 0, except in 600 places. These lie in the infinite h₀-towers of " +
  "the even spheres, from filtration 28 on, where his files stop.</li>" +
  "<li>The ranks of the compositions agree in all 423,837 pairs of places that his table has. Ours has 238,425 more, all products within the infinite h₀-towers.</li>" +
  "<li>The differentials: wherever both programs decide the rank of a d<sub>r</sub>, the ranks are equal, more than 11,000 times not 0. Baer decides 13 ranks that ours leaves open, some of them by hand; with our tables to stem + filtration 84 it is 11. " +
  "His differentials were not an input; the rules are the same.</li></ul>" +
  "<p>Equal ranks do not show that one isomorphism matches all the maps and compositions at once; we have not checked that. Further tests: the EHP sequence is exact up to stem + filtration 26, and up to 22 " +
  "the compositions are associative and compatible with E, H and P. None of this is a proof in Lean, and no expert has reviewed the program.</p>" +
  '<h3 id="unstable-credits">Whose work it is</h3><p>That unstable modules give this E₂-page, and the EHP sequence in it, are known mathematics. <a href="#credits">sseq</a> also has examples that resolve unstable modules; we ' +
  "did not use them. Of Baer’s work we read the paper, the documentation, the file formats and some of the scripts. No code was taken over from either. The code was written with Claude.</p>\n";

const SUB = subnav("Sections of this page", [
  [
    "Tools",
    [
      ["#our-program", "Ext over ℂ", "cmot"],
      ["#algebraic-novikov", "Algebraic Novikov", "algnov"],
      ["#odd-primes", "Odd primes", "oddnov"],
      ["#unstable", "Unstable Adams", "unadams"],
      ["#other-tools", "The programs of others"],
    ],
  ],
]);

page("/tools/", {
  title: "Our computational tools",
  description:
    "The atlas’s own programs: Ext over ℂ, the algebraic Novikov spectral sequence, Ext at the odd primes, and the unstable Adams E₂-page of all spheres.",
  sided: true,
  sub: SUB,
  body:
    '<h1>Our computational tools</h1><p class="lede">Four programs were written for the atlas: <a href="#our-program">one for Ext over ℂ</a>, ' +
    '<a href="#algebraic-novikov">one for the algebraic Novikov spectral sequence</a> at 2, <a href="#odd-primes">one for the odd primes</a>, and <a href="#unstable">one for the unstable Adams spectral sequence</a>. All build on the algorithms of ' +
    'others. <a href="/ext/explainer/">What these spectral sequences are</a>, and what a table from a program of the ' +
    'atlas proves, is said in plain words. <a href="/how-known/">How the values are known</a> counts the groups that need them.</p>\n' +
    // The programs of others stood on this page until 2026-12-22: the ids keep the links to them alive.
    `${OURS}${NOVIKOV}${ODD_PRIMES}${UNSTABLE}<h2 id="other-tools">The programs of others</h2><p><a href="/tools/others/">A page of its own</a> says what each computes and how far it ` +
    `got: ${TOOLS.map((ef) => `<a id="effort-${esc(ef.id)}" href="${esc(effortUrl(ef))}">${inline(ef.title, ef.id)}</a>`).join("; ")}.</p>` +
    `<template id="moved" data-moved="${esc(JSON.stringify(MOVED))}"></template>`,
});

const ODD_COST =
  '<h2 id="odd-cost">Cost of <code>oddnov</code></h2><p>One run for each table, on an AMD Ryzen 7 5700X: at p = 3 on 8 threads, with no other long computation running; at the other primes on 2, while another long computation used it. t is the degree ' +
  "divided by 2p − 2.</p>" +
  '<div class="tablewrap"><table><thead><tr><th scope="col">Prime</th><th scope="col">t up to</th><th scope="col">Complete to stem</th><th scope="col">Threads</th><th scope="col">Time</th>' +
  '<th scope="col">RAM</th></tr></thead><tbody>' +
  ODD.map(
    ({ path, prime, tmax, complete_to_stem: stem, program_run: r }) =>
      `<tr><th scope="row"><a href="${path}">${prime}</a></th><td>${tmax}</td><td>${stem.toLocaleString("en-US")}</td><td>${r.threads}</td><td>${Math.round(r.seconds)} s</td><td>${r.gigabytes.toFixed(1)} GB</td></tr>`,
  ).join("") +
  '</tbody></table></div><p>The runs for p = 7 and 13 used the first version of the program, the others <a href="/tools/#odd-memory">the present one</a>, which needs much less memory: a product into degree t needs only the degrees t, t − 1 and t − p, so older ones can be dropped. Memory sets the range at the larger primes.</p>';

const UNSTABLE_COST =
  '<h2 id="unstable-cost">Cost of <code>unadams</code></h2><p>Measured on 28 December 2026 on an AMD Ryzen 7 5700X (8 cores) with 16 threads, without a graphics card and with no other long computation running. ' +
  "Each time is from the start, the memory is the peak.</p>" +
  '<div class="tablewrap"><table class="pg-numbers"><thead><tr><th scope="col">Stem + filtration</th><th scope="col">E₂ with E, H, P</th><th scope="col">RAM</th>' +
  '<th scope="col">With all compositions</th><th scope="col">RAM</th></tr></thead><tbody>' +
  [
    [50, "0.7 s", "21 MB", "1.3 s", "127 MB"],
    [60, "3.4 s", "66 MB", "5.7 s", "397 MB"],
    [66, "8.8 s", "137 MB", "15 s", "0.8 GB"],
    [76, "42 s", "0.4 GB", "73 s", "2.6 GB"],
  ]
    .map(([t, ...cells]) => `<tr><th scope="row">${t}</th>${cells.map((c) => `<td>${c}</td>`).join("")}</tr>`)
    .join("") +
  "</tbody></table></div>";

page(SPEED, {
  title: "What our programs cost, and why cmot is fast",
  description:
    "Measured time and memory of cmot (Ext over ℂ), algnov (algebraic Novikov), oddnov (odd primes) and unadams, and why cmot is fast.",
  sided: true,
  sub: subnav("Sections of this page", [
    [
      "Page",
      [
        ["#cost", "Cost of cmot", "time and memory"],
        ["#speedup", "Why it is fast", "five steps"],
        ["#novikov-cost", "Cost of algnov", "time and memory"],
        ["#odd-cost", "Cost of oddnov", "one run per prime"],
        ["#unstable-cost", "Cost of unadams", "time and memory"],
      ],
    ],
  ]),
  body:
    '<h1>What our programs cost, and why cmot is fast</h1><p class="lede">' +
    `On one computer <code>cmot</code> computes Ext over ℂ up to stem + filtration ${degree[last]} in ${time(T16[last])}, and <code>algnov</code> the algebraic Novikov ` +
    `spectral sequence up to stem ${novStems[novLast]} in ${time(novTime[novLast])}. What they compute and how to get them is on <a href="/tools/">Our tools</a>.</p>\n` +
    `${COST}\n${SPEEDUP}${NOVIKOV_COST}${ODD_COST}${UNSTABLE_COST}`,
});

page("/tools/others/", {
  title: "Other computational tools",
  description:
    "Programs of others for homotopy groups of spheres: minimal resolutions, Ext, Adams differentials, effective homology. " +
    "What each computes, and how far.",
  sub: subnav("Sections of this page", [
    ["Task", TOOL_GROUPS.map((g) => [`#${g.id}`, esc(g.title), plural(g.tools.length, "program")])],
  ]),
  sided: true,
  body:
    '<h1>Other computational tools</h1><p class="lede">Much of what is known about the stems was computed by machine: ' +
    "minimal resolutions and Ext groups, Adams differentials, effective homology.</p>\n" +
    "<p>What these programs reached, where to find them, and which items of the atlas they bear on, ordered by task; a program that does several " +
    "things stands under its main one. No group in the atlas rests on a computation " +
    'that is not published. The atlas’s own programs are on <a href="/tools/">Our tools</a>. <a href="/how-known/">How the values are known</a> counts the groups that rest on such programs.</p>\n' +
    TOOL_GROUPS.map((g) => `<h2 id="${g.id}">${esc(g.title)}</h2>\n${effortTable(g.tools, true, false)}\n`).join("") +
    effortsChecked(TOOLS),
});
