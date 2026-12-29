// The home page.
import { esc, inline } from "../../lib/md.mjs";
import { isSphereAtlas } from "../../lib/signs.mjs";
import { env, ORIGIN, SITE } from "../config.mjs";
import { ATLAS_ORDER, atlases, B, LIT_NUMBERS, LN, RELEASE, V, VDATE, VERSION } from "../bundle.mjs";
import { fmtN, plainLabel, plural } from "../text.mjs";
import { atlasPath, atlasTag, pageWord } from "../links.mjs";
import { defaultPage, valuesIn, valuesText } from "../console.mjs";
import { atlasDataset, creatorsRef, download, SITE_DATASET_DESC, SITE_DESC } from "../jsonld.mjs";
import { page } from "../frame.mjs";
import { CIT } from "../citation.mjs";
import { explorerBody } from "../explorer.mjs";
import { CONCEPT_MAP } from "../concept-map.mjs";
import { LS } from "../lean-report.mjs";
import { progressLegend, progressOf } from "../progress.mjs";

// the intro's count of proved Lean statements, as /about/ counts them (texts.mjs: lean_proofs)
const LEAN_PROOFS = LS.audit?.proved ?? LN.statements.filter((s) => s.audit === "proved").length;

const mapsFrom = {};
for (const m of V.maps) (mapsFrom[m.from] ??= []).push(m);
// "Go to a group" (assets/find.js): what the atlas has, so that the form can say so where a group is not in it.
const ranges = (id) => Object.values(defaultPage(atlases[id]).ranges || atlases[id].ranges)[0];
const pagesOf = (id) => atlases[id].pages.map(({ target }) => `${target.p}-${target.q}`);
const { x: unstableK, y: unstableN } = ranges("classical_unstable");
const groupRange = (id) => ({ i: ranges(id).x, n: ranges(id).y });
const FIND_GROUP =
  '<form class="find-group" role="search" data-atlas="' +
  esc(
    JSON.stringify({
      stems: [0, ranges("classical_stable").x[1]],
      unstable: { k: unstableK, n: unstableN },
      su: groupRange("classical_su"),
      so: groupRange("classical_so"),
      sp: groupRange("classical_sp"),
      exceptional: { i: ranges("classical_exceptional").x },
      spheres: { motivic: pagesOf("motivic_unstable"), c2: pagesOf("c2_unstable") },
    }),
  ) +
  '">\n<label for="find-group">Go to a group</label> <input id="find-group" name="group" type="search" autocomplete="off" ' +
  'spellcheck="false" placeholder="pi_23(S^9), 20-stem, pi_7(SU(3))"> <button type="submit">Go</button> ' +
  '<span role="status"></span>\n</form>\n';
// The home page opens on the classical unstable atlas (Konrad, 2026-12-04); the console switches to the others.
const homeAtlas = atlases[ATLAS_ORDER[0]];
const HOME_TITLE = `Homotopy groups of spheres: tables in ${ATLAS_ORDER.filter(isSphereAtlas).length} atlases`;
// The author's ORCID iD from CITATION.cff (through the bundle's citation), the one place it is written down.
const ORCID = (CIT.authors.find((x) => String(env.SITE_AUTHOR || "").includes(x.family)) || CIT.authors[0])?.orcid;
const author = {
  "@type": "Person",
  "@id": `${ORIGIN}/#author`,
  name: env.SITE_AUTHOR,
  ...(env.SITE_AUTHOR_URL ? { url: env.SITE_AUTHOR_URL } : {}),
  ...(ORCID ? { sameAs: [ORCID] } : {}),
};
// The first tagged version, v0.1.0 (the news page): when the dataset was first published.
const DATASET_PUBLISHED = "2026-12-06";
// For newcomers, right under the grid (it stood above the console: SEO audit 2026-12-07, the grid started 700 px down).
const NEW_HERE =
  '<p class="legend newhere">New here? A homotopy group π<sub>i</sub>(S<sup>n</sup>) consists of the ' +
  "maps from the i-dimensional sphere to the n-dimensional one, up to deformation. Start with <a " +
  'href="/notes/degree_winding_number_orientation/">the winding number</a> (π<sub>1</sub>(S<sup>1</sup>) = ℤ) and ' +
  '<a href="/notes/hopf_invariant_linking_number/">the Hopf map</a> (π<sub>3</sub>(S<sup>2</sup>) = ℤ), or read <a ' +
  'href="/about/">what the atlas is for</a>. The entries are drafted and checked against their sources by Claude, ' +
  "an AI model; the last step is a proof in Lean, not an expert's review: <a " +
  'href="/about/#how-the-content-is-made-and-checked">how this works</a>.</p>\n' +
  '<p class="legend newhere">The groups stop depending on n once n ≥ k+2 (the stable range): ' +
  "π<sub>n+k</sub>(S<sup>n</sup>) is then the stable stem π<sub>k</sub>" +
  "<sup>s</sup>, for example π<sub>1</sub><sup>s</sup> = ℤ/2, π<sub>2</sub>" +
  '<sup>s</sup> = ℤ/2 and π<sub>3</sub><sup>s</sup> = ℤ/24; they are in <a href="/classical-stable/">the classical ' +
  "stable atlas</a>. For an introduction outside the atlas: <a " +
  'href="https://en.wikipedia.org/wiki/Homotopy_groups_of_spheres" rel="noopener">Wikipedia</a>, <a ' +
  `href="https://ncatlab.org/nlab/show/homotopy+groups+of+spheres" rel="noopener">nLab</a>, and Hatcher's <a ` +
  'href="https://pi.math.cornell.edu/~hatcher/AT/ATpage.html" rel="noopener">Algebraic Topology</a>, §4.1.</p>\n';
page("/", {
  // the searched words first (SEO audit 2026-12-07)
  title: HOME_TITLE,
  description: SITE_DESC,
  script: true,
  module: "progress.js",
  // The atlas as a dataset (CC BY 4.0, atlas.json); schema.org Dataset, as Google Dataset Search reads it.
  ld: {
    "@graph": [
      {
        "@type": "WebSite",
        "@id": `${ORIGIN}/#website`,
        url: `${ORIGIN}/`,
        name: SITE,
        inLanguage: "en",
        publisher: { "@id": author["@id"] },
      },
      author,
      {
        "@type": "Dataset",
        "@id": `${ORIGIN}/#dataset`,
        name: SITE,
        url: `${ORIGIN}/`,
        description: SITE_DATASET_DESC,
        creator: creatorsRef(),
        license: "https://creativecommons.org/licenses/by/4.0/",
        isAccessibleForFree: true,
        inLanguage: "en",
        version: RELEASE || VERSION,
        ...(VDATE ? { dateModified: VDATE } : {}),
        datePublished: DATASET_PUBLISHED,
        // the site's address until the first release has a DOI (CITATION.cff, then the bundle's citation)
        identifier: CIT.doi ? `https://doi.org/${CIT.doi}` : `${ORIGIN}/`,
        publisher: { "@id": author["@id"] },
        measurementTechnique: [
          "Transcription from the literature, each value with its source's theorem, table or page",
          "Checked against the cited statement at its locator (citation checked)",
          "Formalization in Lean 4 on mathlib and TauCeti",
        ],
        // one dataset per atlas, each with its cells file
        hasPart: ATLAS_ORDER.map((id) => atlases[id]).map(atlasDataset),
        keywords: [
          "homotopy groups of spheres",
          "stable homotopy groups of spheres",
          "motivic homotopy theory",
          "A1-homotopy theory",
          "C2-equivariant homotopy theory",
          "étale homotopy theory",
          "algebraic topology",
        ],
        distribution: [
          download("/data/atlas.json", "The whole atlas: entries, families, rules, maps, references, techniques"),
          download("/data/cells.json", "Every cell of every atlas with its values and sources"),
        ],
      },
    ],
  },
  body:
    `<h1>${esc(HOME_TITLE)}</h1>\n` +
    '<p class="lede">This site collects what is known about the homotopy groups of spheres. Besides the classical ' +
    "groups, it covers their motivic, C₂-equivariant and étale versions, and shows how these are related, for example " +
    "by complex realization or by taking fixed points. For every group you can see the paper and the theorem its " +
    "value comes from.</p>\n" +
    explorerBody(homeAtlas, defaultPage(homeAtlas), true, true, FIND_GROUP + NEW_HERE) +
    "\n" +
    // who built it and how: below the grid, which must stay in the first screen (smoke test "answer before controls")
    '<p class="lede">We, Konrad Völkel and Claude, an AI model, built it together. Claude went through ' +
    `${fmtN(LIT_NUMBERS.considered)} research papers, read ${fmtN(LIT_NUMBERS.read)} of them, at first only for ` +
    "their statements, not their proofs, and wrote down each value together with its source. Because the theories are related, a group known in one of them often determines a " +
    "group in another, or at least limits what it can be. The tables show where that happens and which groups are " +
    "still unknown. Nearly every group is also stated in Lean" +
    // a build without the Lean audit knows no proofs: leave the count out rather than print 0
    (LEAN_PROOFS ? `, and ${fmtN(LEAN_PROOFS)} of these statements are proved` : "") +
    '. Some groups are in no source we found and are our own conclusions, not refereed: <a href="/new-results/">new results</a>.</p>\n' +
    "<h2>The atlases</h2>\n" +
    '<p class="lede">Three of them hold the homotopy of the groups acting on spheres, SU(n), SO(n) and Sp(n), and one that of the exceptional groups G₂, F₄, E₆, E₇ and E₈. Four more hold the motivic homotopy of the split groups over a field: SLₙ, Spinₙ, Spₙ and the exceptional ones. Four have the same groups over the complex numbers, with complex conjugation as an action of C₂. The last one has the homotopy of other spectra than the sphere: ko, ku, tmf and the K(1)-local sphere.</p>\n' +
    `${CONCEPT_MAP}\n` +
    '<div class="cards atlases">' +
    ATLAS_ORDER.map((id) => atlases[id])
      .map(
        (a) =>
          `<div class="card"><h3><a href="${atlasPath(a.id)}">${atlasTag(a.id)}</a></h3><p>` +
          `${inline(a.description || "", a.id)}</p>\n` +
          '<p class="legend">' +
          (B.counts.per_atlas[a.id]
            ? `${plural(B.counts.per_atlas[a.id], "result")} · ${valuesText(valuesIn(a))}`
            : "nothing catalogued yet; maps from other atlases only") +
          (a.paged ? ` · ${a.pages.length} ${pageWord(a.id, a.pages.length)}` : "") +
          "</p>\n" +
          ((mapsFrom[a.id] || []).length
            ? '<p class="legend">Maps out: ' +
              mapsFrom[a.id]
                .map(
                  (m) =>
                    `${esc(plainLabel(m.label))} → <a href="${atlasPath(m.to)}">` +
                    `${esc(plainLabel(atlases[m.to].label))}</a>`,
                )
                .join("; ") +
              "</p>"
            : "") +
          "</div>",
      )
      .join("") +
    "</div>\n" +
    "<h2>How far are we?</h2>\n" +
    "<p>The stable stems up to our goal: each column is one group.</p>\n" +
    progressLegend() +
    progressOf("classical_stable") +
    '<p><a href="/progress/">The same for every atlas</a>, with one square for each group.</p>\n' +
    "<h2>Two roadmaps</h2>\n" +
    '<ul><li><a href="/open/">Open problems</a>: conjectures and open cells across all atlases, with what the ' +
    "other atlases say about them.</li>\n" +
    `<li><a href="/lean/">Formalization</a>: the atlases' statements as Lean stubs, and the notions mathlib and ` +
    "TauCeti are missing for them.</li></ul>\n" +
    '<p>Start with the <a href="/conventions/">conventions</a> before comparing with a paper; indexing differs ' +
    "across the literature.</p>",
});
