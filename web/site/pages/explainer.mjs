// /ext/explainer/: the spectral sequences in plain language, and what the atlas's programs, the literature and Lean
// each prove (SPEC §13.44). Numbers come from the tables of web/site/ext.mjs, never from prose.
import { esc } from "../../lib/md.mjs";
import { refs } from "../bundle.mjs";
import { REPO } from "../config.mjs";
import { BOUND_STEMS, EXT, LARGE, LAST_STEM, RANGES, rangeText, stemLength } from "../ext.mjs";
import { stemUrl } from "../group-index.mjs";
import { shortRef } from "../links.mjs";
import { pageGraph } from "../jsonld.mjs";
import { page } from "../frame.mjs";
import { SUB, crumbs } from "./ext.mjs";

const cite = (id, locator) => `<a href="/refs/#ref-${id}">${esc(shortRef(refs[id]))}</a>, ${locator}`;
const zenodo = (n, name) => `<a href="https://zenodo.org/records/${n}">${esc(name)}</a>`;
const arxiv = (id, name, locator) =>
  `<a href="https://arxiv.org/abs/${id}">${name}, arXiv ${id}</a>${locator ? `, ${locator}` : ""}`;
const leanFile = (file, text) =>
  REPO
    ? `<a href="${REPO}/blob/main/lean/AtlasOfSpheres/Theory/Steenrod/${file}">${text}</a>`
    : `<code>${esc(file)}</code>, ${text}`;
const pi = (k) => `π<sub>${k}</sub><sup>s</sup>`;

// The stem the page works through: the Kervaire stem, open, with a bound of the atlas. Its numbers are the table's.
const K = 126;
const kervaire = LARGE.stems.get(K);
if (!kervaire || kervaire.bound >= kervaire.e3) throw new Error(`explainer: stem ${K} has no sharper bound`);
if (stemLength(K) !== null) throw new Error(`explainer: stem ${K} now has a value; rewrite the worked example`);
if (!(RANGES.get(K)?.[1] < kervaire.bound))
  throw new Error(`explainer: the dataset says no more on stem ${K} than the bound`);

const TITLE = "What a spectral sequence is, in plain words";
const DESCRIPTION =
  "The Adams spectral sequence, its motivic form and the cofibre of τ without prerequisites, and what the atlas's " +
  "programs and its Lean files each prove.";

page("/ext/explainer/", {
  sided: true,
  text: true,
  above: SUB("/ext/explainer/"),
  title: TITLE,
  description: DESCRIPTION,
  ld: pageGraph({
    path: "/ext/explainer/",
    title: TITLE,
    description: DESCRIPTION,
    trail: [
      ["How the groups are computed", "/ext/"],
      ["In plain words", null],
    ],
  }),
  body:
    `${crumbs("In plain words")}\n<h1>What a spectral sequence is, in plain words</h1>\n` +
    '<p class="lede">The other pages here use the words E₂ page, differential and E<sub>∞</sub> as known. This one says ' +
    "what they mean, what the three spectral sequences behind the higher stems are, and why the atlas can publish an " +
    `upper bound for stem ${K} but not the group. The last section says what the atlas's own programs prove, what its ` +
    "Lean files prove, and how far apart the two still are.</p>\n" +
    // 1. the machine itself
    '<h2 id="pages">Pages, differentials, and the answer in layers</h2>\n' +
    "<p>A spectral sequence computes a group it cannot reach directly. It starts from something an algebraist can " +
    "compute — a grid of vector spaces, called the E₂ page — and corrects it in rounds. In each round r a map " +
    "d<sub>r</sub>, the differential, goes from each place of the grid to another place, and " +
    "d<sub>r</sub>d<sub>r</sub> = 0. The next page E<sub>r+1</sub> is what the map leaves: the kernel of the map out " +
    "of a place, modulo the image of the map into it. A class that is hit by a differential, and a class that supports " +
    "one, both disappear. What survives every round is the E<sub>∞</sub> page.</p>\n" +
    "<p><strong>Why E<sub>∞</sub> is not yet the answer.</strong> The group being computed is not E<sub>∞</sub>. It " +
    "carries a filtration — a chain of subgroups — and E<sub>∞</sub> is the associated graded of that filtration: the " +
    "successive quotients, not the group. Two groups with the same quotients can differ: a stem with two surviving " +
    "classes may be ℤ/4 or ℤ/2 ⊕ ℤ/2, and deciding which is the <em>extension problem</em>, the third of " +
    `the <a href="/ext/">four steps</a>. So in a positive stem the number n of surviving classes gives the ` +
    "order of the 2-primary part, 2<sup>n</sup>, but in general not the group. While some differentials are unknown, " +
    "the classes still left give only an upper bound for the order.</p>\n" +
    "<p>Two more things are needed before a page is a proof: that the spectral sequence converges to what one wants " +
    "(for the classical Adams spectral sequence, the stems completed at 2 — " +
    `${arxiv("1501.02872", "Guillou–Isaksen", "p. 1")}; over ℂ, ${cite("DuggerIsaksen2010", "Corollary 7.15")}), and ` +
    "that no differential has been missed. A page with every differential known is a complete computation; a page with " +
    "some of them known gives bounds, which is where this atlas stands in most stems beyond stem 93.</p>\n" +
    // 2. Adams
    '<h2 id="adams">The Adams spectral sequence</h2>\n' +
    "<p>Its E₂ page is Ext over the Steenrod algebra: Ext<sup>f,t</sup>(𝔽₂, 𝔽₂), drawn with the stem n = t − f across " +
    "and the Adams filtration f upwards. It converges to the stable stems completed at 2. A differential d<sub>r</sub> " +
    "lowers the stem by one and raises the filtration by r, so every differential out of stem n lands in stem n − 1 — " +
    "whatever its length. Multiplication by the class h₀ stands for multiplication by 2, which is why a column of " +
    "h₀-multiples in a stem means a cyclic group of that height, and why the endless tower in stem 0 is the " +
    `2-completion ℤ₂ of ${pi(0)} = ℤ. ` +
    `<a href="${EXT.classical.path}">The classical page</a> shows the classes with their names up to stem ${LAST_STEM}, ` +
    `and <a href="/ext/#method">how Ext is computed</a> says how a minimal resolution gives them.</p>\n` +
    "<p>The E₂ page is finite work in every degree, and a program can do it. The differentials are not: each one is a " +
    "statement about maps of spectra, and published computations spend most of their effort there.</p>\n" +
    // 3. motivic
    '<h2 id="motivic">The same machine over ℂ</h2>\n' +
    "<p>Motivic homotopy theory over ℂ has the same spectral sequence with one grading more, the weight, and scalars " +
    "𝔽₂[τ] instead of 𝔽₂, where τ has weight −1. Its differentials respect the weight. Setting τ = 1 gives the " +
    "classical picture back, so the motivic page contains the classical one and knows something the classical page " +
    "does not: a classical differential comes from a motivic one, and a motivic one keeps the weight. Since τ " +
    "lowers it by one, a class can hit a class of the same weight, or a τ-multiple of a class of larger weight, but " +
    "not a class of smaller weight; only τ-torsion can interfere with this, and the bounds take it into account. " +
    `<a href="${EXT.motivic.path}">The page over ℂ</a> carries the weights and the τ-torsion, and ` +
    `<a href="${LARGE.path}#bounds">the bounds</a> are built on them.</p>\n` +
    // 4. the cofibre of tau
    '<h2 id="ctau">The cofibre of τ, and the algebraic Novikov spectral sequence</h2>\n' +
    "<p>Multiplication by τ is a map of motivic spectra, and like every map it has a cofibre, written Cτ. The motivic " +
    "Adams spectral sequence of Cτ is simpler than that of the sphere, because killing τ kills many products. Two " +
    "facts make it the lever behind the published computation to dimension 90 and behind the bounds here:</p>\n" +
    "<ul>" +
    `<li><strong>It is algebraic.</strong> By a theorem of ${arxiv("1809.09290", "Gheorghe, Wang and Xu")} it is the ` +
    "algebraic Novikov spectral sequence — a purely algebraic object, built from a resolution over BP<sub>*</sub>BP, " +
    "whose differentials a program can compute without knowing anything about maps of spectra. The atlas's program " +
    `<a href="/tools/#algebraic-novikov">algnov</a> computes them, and they are what carried ` +
    `<a href="/refs/#ref-IsaksenWangXu2023">Isaksen, Wang and Xu</a> to dimension 90.</li>` +
    "<li><strong>It constrains the sphere.</strong> Cτ sits in a cofibre sequence with two copies of the motivic " +
    "sphere, and the map to it is reduction mod τ. If a class of the sphere reduces to a class of Cτ that supports a " +
    "differential, then the class of the sphere does not survive either.</li>" +
    "</ul>\n" +
    "<p><strong>What that last step does not give.</strong> It says that <em>some</em> differential leaves the class, " +
    "not which one: neither its length, which can be shorter, nor its target, which is determined only modulo τ or is " +
    `τ-divisible (${arxiv("1809.09290", "Gheorghe–Wang–Xu", "§1.3")}). Whether a class of Cτ comes from the sphere at ` +
    "all, the hidden τ-extensions, and the arguments by Toda brackets and shuffling that published computations need " +
    "are not settled by it. <strong>The step is not algorithmic</strong>; the bookkeeping around it is.</p>\n" +
    "<p>The bounds here need none of that, and that is why they exist. A differential out of stem n lands in stem " +
    "n − 1 whatever its length, so counting what cannot survive in a stem is insensitive to the length. Naming a class " +
    "needs the length; bounding a stem does not.</p>\n" +
    // 5. the worked example
    `<h2 id="bound">Why stem ${K} has a bound and no group</h2>\n` +
    `<p>Stem ${K} is the last dimension of the ` +
    '<a href="/open/solved/#problem-kervaire_invariant_problem">Kervaire invariant one problem</a>: an element of Kervaire ' +
    `invariant one exists there (${cite("LinWangXu2024", "Theorem 1.1")}), and the group ${pi(K)} is not known. On the ` +
    `E₂ page it has ${kervaire.e2} classes. The published d₂ leave ${kervaire.e3} of them ` +
    `(${zenodo(8021736, "Beauvais-Feisthauer–Chatham–Chua")}, the dataset behind ` +
    `<a href="${LARGE.path}#stems">the large table</a>), and the longer differentials that the tables force leave ` +
    `${kervaire.bound}. That count is <a href="${LARGE.path}#bounds">concluded here</a>, not stated by a source; it covers the stems ` +
    `${BOUND_STEMS[0]} to ${BOUND_STEMS[1]}. The published dataset of Lin, Wang and Xu settles many more differentials: ` +
    `<a href="${LARGE.path}#ranges">by the atlas’s count of it</a> the 2-primary part has <strong>${rangeText(K)}</strong>. ` +
    "What is missing for a group is every one of the things named above: which classes among those left really " +
    "survive, and how the survivors are extended into one another. Each of the two is an open problem of its own, and " +
    "neither is a computation the atlas could run.</p>\n" +
    // 6. the honest part
    '<h2 id="layers">What is proved, what is computed, and what is checked in Lean</h2>\n' +
    "<p>Three kinds of claim stand beside each other on this site, and they are not worth the same.</p>\n" +
    '<div class="tablewrap"><table><thead><tr><th scope="col">Kind</th><th scope="col">What it is good for</th>' +
    '<th scope="col">What it does not settle</th></tr></thead><tbody>' +
    '<tr><th scope="row">A published value with a locator</th><td>The state of the mathematics. The atlas marks it ' +
    "<em>citation checked</em> once the cited statement was read at the stated theorem number " +
    '(<a href="/about/#how-the-content-is-made-and-checked">how that is done</a>)</td><td>Whether the published proof ' +
    "is right; the atlas reads statements, not proofs</td></tr>" +
    '<tr><th scope="row">A table from the atlas\'s own programs</th><td>Numbers nobody has published: Ext over ℂ up to ' +
    `stem + filtration ${LARGE.tmax}, and the differentials of Cτ to stem 180. Both agree with every published table ` +
    "on the whole common range, which is checked in each run</td><td>Nothing on its own. No person has refereed either " +
    'program. On the pages such a table is labelled <a href="/ext/#labels">computation by the atlas</a>, and <em>Lean-verified</em> in the range that Lean has checked. A value that rests only on them may enter the atlas, marked as computed here and not found in the literature: ' +
    "weaker than a preprint, better than nothing. So far there is none; what the programs gave appears as bounds that name what they rest on</td></tr>" +
    '<tr><th scope="row">A Lean proof</th><td>The top of the ladder: a statement checked by the kernel against mathlib ' +
    'and TauCeti, with no <code>sorry</code> (<a href="/lean/">the roadmap</a>)</td><td>Everything not stated. Of the ' +
    "Ext tables, only small ranges are proved; of the differentials and the groups beyond stem 90, nothing</td></tr>" +
    "</tbody></table></div>\n" +
    "<p><strong>How far the two sides are apart today.</strong> The programs are written in Rust and the proofs in " +
    "Lean. One small range connects them: the resolution that " +
    `<a href="/tools/#our-program">cmot</a> computed for stem + filtration ≤ 30 is checked by Lean's kernel. ` +
    "Beyond that range, and for products, differentials and " +
    '<a href="/tools/#algebraic-novikov">algnov</a>, nothing is.</p>\n' +
    "<p><strong>What a bridge needs.</strong> Three things, which exist for Ext over ℂ and not for the differentials:</p>\n" +
    "<ol>" +
    "<li><strong>A formal statement.</strong> Lean must be able to say what is being computed. For Ext over the " +
    "Steenrod algebra this exists in this project; for the Adams spectral sequence, its differentials and its " +
    "convergence, it does not — neither here nor in mathlib or TauCeti.</li>" +
    "<li><strong>A certificate.</strong> The program must emit, beside its answer, data that make the answer checkable " +
    "without repeating the computation: generators, differentials, and a contraction witnessing exactness.</li>" +
    "<li><strong>A checker.</strong> A function in Lean that reads the certificate, decides whether it is valid, and a " +
    "theorem saying that a valid certificate gives the result. Then the kernel, not the program, is what is trusted.</li>" +
    "</ol>\n" +
    "<p><strong>What is built.</strong> The pattern above runs in small ranges in " +
    `${leanFile("SteenrodResolution.lean", "lean/AtlasOfSpheres/Theory/Steenrod/")}: a program writes a certificate, ` +
    "Lean checks it and derives Ext from the check, so the data are not trusted. " +
    `${leanFile("SteenrodExt.lean", "The dimension of every classical Ext group")} was first proved for stem + filtration ≤ 20, ` +
    `and ${leanFile("MotivicExt.lean", "Ext over ℂ")} for stem + filtration ≤ 16, both from a Python ` +
    `program of the atlas; and ${leanFile("MotivicBitExt.lean", "Ext over ℂ from the output of cmot")} for stem + filtration ≤ 30. ` +
    `The same output gives, ${leanFile("MotivicBitExtMore.lean", "in the same range")}, classical Ext at τ = 1 and Ext modulo τ. ` +
    "Those ranges are small beside the tables above. These are theorems about Ext: they confirm the output in " +
    "these degrees, they say nothing about the program elsewhere, and they prove no stable stem. The range is limited by the check in " +
    "Lean, not by the program that writes the certificate.</p>\n",
});
