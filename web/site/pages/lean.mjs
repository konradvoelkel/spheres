// /lean/: what is proved and what to prove next. The catalogue behind it has pages of its own (SPEC §9.15): /lean/statements/ with a
// page per atlas and one for the map rules, /lean/definitions/, /lean/elsewhere/.
import {
  atlasSummary,
  hasLeanPage,
  companionAnchor,
  itemRows,
  KIND_WORDS,
  leanAnchor,
  proofLabel,
  proofShort,
  representative,
  stmtCode,
} from "../../lib/lean.mjs";
import { esc, inline, tex } from "../../lib/md.mjs";
import { ATLAS_ORDER, atlases, B, LEAN_BY, LN, refs } from "../bundle.mjs";
import { cap, plainLabel, plural } from "../text.mjs";
import { REPO } from "../config.mjs";
import { cellResult, provedResultsHtml } from "../lean-results.mjs";
import { writeLater } from "../output.mjs";
import {
  atlasPath,
  atlasTag,
  itemLink,
  itemTitleText,
  itemUrl,
  kindOf,
  LEAN_PAGES,
  leanAtlasPath,
  leanAtlasUrl,
  leanHref,
  shortRef,
  titleHtml,
} from "../links.mjs";
import { itemBadge, leanProved } from "../badges.mjs";
import { atlasButton, page, subnav } from "../frame.mjs";
import { countOf, glossaryHtml, kindWord, leanDoc } from "../lean-blocks.mjs";
import {
  COMPS,
  leanEntries,
  LS,
  mapRuleStmts,
  nProofs,
  nProofsC2,
  nProofsClassical,
  nProofsGroups,
  nProofsMotivic,
  nProvedLean,
  PROVED,
  TC,
} from "../lean-report.mjs";
import {
  atlasTargets,
  effortsChecked,
  effortTable,
  IN_HOTT,
  IN_OLD_LEAN,
  IN_OTHER,
  LEAN4,
  mathlibTargets,
  openTargets,
  OTHER_SYSTEMS,
  provedTargets,
  targetObj,
  TARGETS_JSON,
} from "../efforts.mjs";

const proofSummary = (ss) =>
  Object.entries(countOf(ss.map(proofLabel)))
    .map(([k, n]) => (n === ss.length ? `all ${esc(k)}` : `${n} ${esc(k)}`))
    .join(", ");
// An item link that lands on the item's Lean section; a map rule's statement is on the page of the map rules.
const leanLink = (id) =>
  '<a href="' +
  (kindOf(id)[0] !== "map_rule" ? `${itemUrl(id)}#lean` : LEAN_BY.statements[id] ? leanHref(id) : itemUrl(id)) +
  `" title="${esc(id)}">${titleHtml(kindOf(id)[1])}</a>`;
const skipCount = (cat) => LN.skipped.filter((s) => s.category === cat).length;
// The open values without a bound (Konrad, 2026-12-18), or with an order only: no statement, so they are counted as open, not among the
// items whose statement is missing.
const OPEN_VALUES = LN.open || [];
// What an atlas has besides its statements: items whose statement is missing, and open values.
const withoutNotes = (sm) =>
  [
    sm.skipped
      ? `${plural(sm.skipped, "item")} whose statement is not formalized here (<a href="${LEAN_PAGES.statements}#skipped">which</a>)`
      : "",
    sm.open
      ? `${plural(sm.open, "open value")} without a statement (<a href="${LEAN_PAGES.statements}#open-values">which</a>)`
      : "",
  ].filter(Boolean);
const leanAtlases = ATLAS_ORDER.filter((aid) => atlases[aid]);
const atlasLean = (aid) => {
  const sm = atlasSummary(LN, aid);
  const rows = itemRows(LN, aid, ["entry", "family", "rule", "table"]);
  const ex = representative(LN.statements.filter((s) => s.atlas === aid && s.kind !== "map_rule"));
  const kinds = ["entry", "table", "family", "rule", "map_rule"]
    .filter((k) => sm.kinds[k])
    .map((k) => `${sm.kinds[k]} ${kindWord(k, sm.kinds[k])}`);
  const notes = withoutNotes(sm);
  return (
    `<p>${plural(sm.statements, "statement")}: ${kinds.join(", ")}.` +
    (notes.length ? ` ${notes.join("; ")}.` : "") +
    "</p>" +
    (ex ? `<p class="legend">For example, from ${itemLink(ex.item)}:</p><pre>${esc(stmtCode(ex, false))}</pre>` : "") +
    (rows.length
      ? `<h2>By item (${rows.length})</h2>` +
        '<div class="tablewrap"><table><thead><tr><th scope="col">Item</th><th scope="col">Kind</th>' +
        '<th scope="col">Statements</th><th scope="col">Proof</th><th scope="col">File</th></tr></thead><tbody>' +
        rows
          .map((r) => {
            const [, it] = kindOf(r.item);
            return (
              `<tr><th scope="row"><a href="${itemUrl(r.item)}#lean" title="${esc(r.item)}">${titleHtml(it)}</a> ` +
              `${itemBadge(it)}</th><td>${esc(KIND_WORDS[r.kind][0])}</td>` +
              `<td>${r.statements.length}` +
              (r.skipped ? ` <span class="legend">(${r.skipped} without)</span>` : "") +
              (r.open ? ` <span class="legend">(${r.open} open)</span>` : "") +
              `</td><td>${proofSummary(r.statements)}</td>` +
              "<td>" +
              [...r.files].map((f) => `<code>${esc(f.replace(/^lean\/AtlasOfSpheres\//, ""))}</code>`).join(", ") +
              "</td></tr>"
            );
          })
          .join("") +
        "</tbody></table></div>"
      : "")
  );
};

/** An atlas with fewer than two items that have a statement, in one line: its statements, and why the others have none. */
const fewLine = (aid) => {
  const stated = itemRows(LN, aid);
  const missing = LN.skipped.filter((s) => s.atlas === aid);
  const reasons = Object.entries(countOf(missing.map((s) => s.category)))
    .sort(([, m], [, n]) => n - m)
    .map(
      ([category, n], _, all) =>
        `${all.length > 1 ? `${n} ` : ""}because ${esc(LN.categories[category].replace(/ \(SPEC .*\)$|: .*$/, ""))}`,
    );
  const open = OPEN_VALUES.filter((s) => s.atlas === aid).length;
  const statedWords = stated.map(
    (row) =>
      `<a href="${leanHref(row.item)}">${titleHtml(kindOf(row.item)[1])}</a> (${row.statements.length === 1 ? esc(proofLabel(row.statements[0])) : proofSummary(row.statements)})`,
  );
  return (
    `<li id="atlas-${aid}"><a href="${atlasPath(aid)}">${atlasTag(aid)}</a>: ` +
    [
      statedWords.length ? `a statement for ${statedWords.join(", and for ")}` : "no statement",
      reasons.length &&
        `<a href="#skipped">${plural(missing.length, "value or rule", "values or rules")} without one</a>, ${reasons.join(", ")}`,
      open && `<a href="#open-values">${plural(open, "open value")}</a>`,
    ]
      .filter(Boolean)
      .join("; ") +
    ".</li>"
  );
};

// What "proved in Lean" says and what it does not, in one place; the other pages link here instead of repeating it.
const COVERS =
  '<h2 id="covers">What a proof covers</h2>\n<ul>' +
  "<li><strong>The proof is checked by Lean's kernel.</strong> Nothing here is “proved in Lean” while its proof has a " +
  "<code>sorry</code>, and the only axioms are Lean's standard three: <code>propext</code>, <code>Quot.sound</code> " +
  'and <code>Classical.choice</code> (<a href="/lean/definitions/#toolchain">how this is audited</a>).</li>' +
  "<li><strong>The statement is not.</strong> That it says what the atlas means, and that the definitions it uses are " +
  "the right ones, a person has to read. Every statement is on the page of its item; the definitions are in the " +
  "same repository, or in mathlib and TauCeti.</li>" +
  "<li><strong>Whose definitions.</strong> Homotopy groups of spheres are mathlib's, stable stems TauCeti's. The " +
  "C₂-equivariant, motivic and étale notions and the exceptional groups are defined in this project, and we know of " +
  "nobody outside it who has checked them. That they agree with the literature is in general not proved in Lean.</li>" +
  "<li><strong>A group, not its generators.</strong> A proved table cell gives the group up to isomorphism. Which " +
  "element generates it is not part of the statement.</li>" +
  "<li><strong>Some statements say less than the text of their item</strong>, for example that a group is not zero " +
  "where the text names an element. " +
  (REPO
    ? `We keep <a href="${esc(REPO)}/blob/${esc(B.version.commit)}/research/lean-weaker-statements.md">a list</a> ` +
      "of them; "
    : "") +
  "none of those we know of is proved so far.</li></ul>";

const PROVED_SECTION =
  '<h2 id="proved">Proved in Lean</h2>\n' +
  (LN.audited
    ? (PROVED[0].statements.length
        ? provedResultsHtml(PROVED[0].statements, (id) => titleHtml(kindOf(id)[1]))
        : "<p>No statement is proved yet.</p>") +
      '<p class="legend">The same list as a file: <a href="/data/lean-proved.json" download>' +
      "<code>/data/lean-proved.json</code></a> (every proved statement with its item, page, declaration, file and " +
      'axioms class); all statements with their axioms are in <a href="/data/lean-audit.json">' +
      "<code>/data/lean-audit.json</code></a>.</p>"
    : "<p>This build has no audit of the Lean files, so it cannot say which proofs are complete (it has " +
      plural(LN.statements.filter((x) => x.proof === "edited").length, "statement") +
      " with an edited proof).</p>");

// The conditional theorems (lean/AtlasOfSpheres/Theory/Conditional/; Konrad, 2026-12-27: the site mentions them). They prove no
// value and count nowhere. The two numbers and the range are compared with the Lean files by tests/test_conditional_stems.py.
const CONDITIONAL = { whole: 99, onlyAtTwo: 9, all: 98 };
const inRepo = (path, words) =>
  REPO ? `<a href="${esc(REPO)}/blob/${esc(B.version.commit)}/${path}">${words}</a>` : words;
const conditionalSection = (stems) =>
  '<h2 id="conditional">Proved from named hypotheses</h2>\n' +
  `<p>For ${CONDITIONAL.whole + CONDITIONAL.onlyAtTwo} stable stems, every one up to ${CONDITIONAL.all} and some beyond, we have ` +
  "<em>conditional</em> proofs: Lean checks that the group follows from a list of named hypotheses, which are not " +
  `proved in Lean. For ${CONDITIONAL.whole} of them the conclusion is the whole group that the atlas states; for the other ` +
  `${CONDITIONAL.onlyAtTwo} it is about the prime 2 only, and leaves a short list of groups. None of these stems counts as ` +
  "proved in Lean here, on the strength of such a theorem.</p>\n<ul>" +
  "<li><strong>The hypotheses</strong> are rows of the published machine tables of " +
  '<a href="/refs/#ref-LinWangXu2024Dataset">Lin, Wang and Xu</a>, printed theorems, standard facts, and for some stems ' +
  `arguments of our own that nobody has refereed. ${inRepo("research/conditional-inputs.md", "Each has a card")} with its ` +
  "source and its Lean statement.</li>" +
  "<li><strong>What they add to a value.</strong> It is written down what the value rests on, and the steps from there to the group have " +
  "no gap. In stem 85 this work found a step that our argument had left out; it has been added.</li>" +
  "<li><strong>What they do not add.</strong> Lean does not notice a wrong hypothesis. The hypotheses were compared with their sources by " +
  "further instances of Claude, not by an expert, and the long lists of rows of the lower stems by a program.</li>" +
  "<li><strong>What closing the gap would give.</strong> " +
  (stems >= 0 ? `Without hypotheses, Lean has the stable stems through ${stems} so far. ` : "") +
  `With all the hypotheses proved, it would have these ${CONDITIONAL.whole} stems as whole groups. Missing are above all the ` +
  "Adams spectral sequence and its convergence to the stable stems, the differentials of the tables, and the theorems we quote.</li></ul>" +
  `<p class="legend">${inRepo("research/conditional-stems.md", "How these proofs are made")}, stem by stem.</p>`;

const LEAN_SUB = subnav("Sections of this page", [
  [
    "Page",
    [
      ["#covers", "Covers", "what a proof says"],
      ["#proved", "Proved", LN.audited ? `${PROVED[0].statements.length} in Lean` : "no audit"],
      ["#conditional", "Conditional", "from hypotheses"],
      ["#targets", "Targets", "to prove"],
      ["#more", "More", "statements, names, others"],
    ],
  ],
]);
// Anchors that stood on /lean/ until 2026-12-23, by their beginning, and the page that has them now (assets/download.js).
const MOVED = [
  ["lean-def-", LEAN_PAGES.definitions],
  ...["glossary", "companions", "named", "t-", "toolchain"].map((x) => [x, LEAN_PAGES.definitions]),
  ...["effort-", "mathlib", "agda-ahead", "other-"].map((x) => [x, LEAN_PAGES.elsewhere]),
  ...leanAtlases.map((aid) => [`atlas-${aid}`, leanAtlasUrl(aid)]),
  ...["map-rules", "lean-"].map((x) => [x, LEAN_PAGES.maps]),
  ...["by-atlas", "skipped", "open-values"].map((x) => [x, LEAN_PAGES.statements]),
];

// Where cubical Agda is ahead (Konrad, 2026-12-10, to invite the Lean community). Until 2026-12-18 the paragraph named the
// Cubical library's theorems behind the classical table that Lean lacked (πₙ(Sⁿ) ≅ ℤ, Freudenthal, Brunerie's
// π₄(S³)), with counts taken by hand; it hid itself when the last of them, `serre_stem_1`, was proved here. It came back
// on 2026-12-21 (Konrad) for a project outside the library, suggested by a reader (submission #1, read at a pinned
// commit, its build not run): shown while its efforts record is in the data and Lean has fewer stable stems than it.
const AGDA_PROJECT_ID = "cubical_synthetic_hopf_stable_stems";
const AGDA_PROJECT_STEMS = 13; // the project's StableStems record: s ≤ 13 at the commit read
const AGDA_PROJECT = IN_HOTT.find((ef) => ef.id === AGDA_PROJECT_ID);
// the stable stems Lean has without a gap: k0, k1, … proved by the audit
const LEAN_STEMS = (() => {
  const proved = new Set(
    (LEAN_BY.statements.toda_stable_stems || []).filter((s) => s.audit === "proved").map((s) => s.key),
  );
  let k = -1;
  while (proved.has(`toda_stable_stems.k${k + 1}`)) k += 1;
  return k;
})();
const AGDA_AHEAD_HTML =
  !AGDA_PROJECT || LEAN_STEMS >= AGDA_PROJECT_STEMS
    ? ""
    : '<h3 id="agda-ahead">Where cubical Agda is ahead</h3>\n' +
      "<p>The theorems of the Cubical library behind the classical table, πₙ(Sⁿ) ≅ ℤ, Freudenthal's suspension " +
      `theorem and Brunerie's π₄(S³) ≅ ℤ/2, are proved in Lean now, Brunerie's last, for the statement ${leanLink("serre_stem_1")}. Beyond the ` +
      `library, a project written by LLM agents, <a href="#effort-${AGDA_PROJECT_ID}">synthetic-hopf-and-bs3</a> ` +
      "(2026), states in safe cubical Agda an explicit group isomorphism for every π<sub>n+s</sub>(Sⁿ) with " +
      `s ≤ ${AGDA_PROJECT_STEMS} and every n, ℤ/504 in stem 11 among them, and gives a proof of each; its values ` +
      `agree with this atlas. Lean has the stable stems through ${LEAN_STEMS}, in the table ` +
      `${leanLink("toda_stable_stems")}. The atlas has not run the project's build and has read only part of ` +
      "its files (the record says which). The Agda proofs are about the spheres of homotopy type theory; that " +
      "these agree with the classical ones is a known theorem, not itself formalized.</p>";
// ---------- targets: statements with `sorry` that we would like to see proved, and how to begin ----------
const SOURCE_ROLES = new Set(["original", "transcribed_from"]);
const targetSource = (t) => {
  const cs = targetObj(t)?.citations || [];
  const c = cs.find((x) => SOURCE_ROLES.has(x.role)) || cs[0];
  return c ? `${esc(shortRef(refs[c.ref]))}, ${inline(c.locator, t.item)}` : "";
};
const targetTable = (ts) =>
  '<div class="tablewrap"><table><thead><tr><th scope="col">Statement</th><th scope="col">Level</th>' +
  '<th scope="col">Where it stands</th><th scope="col">Missing</th><th scope="col">To start from</th></tr></thead><tbody>' +
  ts
    .map((t) => {
      const s = t.stmts[0];
      const value = s && cellResult(s);
      const src = targetSource(t);
      return (
        '<tr><th scope="row">' +
        (s
          ? `<a href="${esc(leanHref(t.item, leanAnchor(s.key)))}">${value ? tex(value, false, `/lean/ ${s.key}`) : titleHtml(t.it)}</a>` +
            `<br><code class="legend">${esc(s.key)}</code>`
          : itemLink(t.item)) +
        (src ? `<br><span class="legend">${src}</span>` : "") +
        `</th><td>${esc(t.difficulty || "")}</td><td>${inline(t.why, t.item)}</td><td>${t.missing ? inline(t.missing, t.item) : ""}</td>` +
        `<td>${(t.needs || []).map((n) => `<code>${esc(n)}</code>`).join(", ")}</td></tr>`
      );
    })
    .join("") +
  "</tbody></table></div>";
const TARGETS_SECTION =
  '<h2 id="targets">Targets</h2>\n' +
  "<p>Statements for anyone, or any program, looking for something to prove. Each is one declaration in the repository " +
  "whose proof is <code>sorry</code>, with its source. None is a warm-up: what followed quickly from mathlib, TauCeti " +
  "and our own theorems is proved. The levels are our guesses. The same list as JSON, with the Lean " +
  'statements and all sources: <a href="/data/lean-targets.json"><code>/data/lean-targets.json</code></a>.</p>\n' +
  (atlasTargets.length ? targetTable(atlasTargets) : "<p>None selected at the moment.</p>") +
  '\n<h3 id="prove-one">How to prove one</h3>\n<ol>' +
  `<li>Clone ${REPO ? `<a href="${esc(REPO)}">the repository</a>` : "the repository"}.</li>` +
  "<li>In the folder <code>lean/</code> run <code>lake exe cache get &amp;&amp; lake build</code>. mathlib comes from its " +
  "cache (about 7 GB), TauCeti and our files are built from source.</li>" +
  "<li>Open the statement's file, linked at the statement, and replace the <code>sorry</code> below the line " +
  "<code>ATLAS-PROOF</code>. The statement above that line is generated and stays as it is.</li>" +
  '<li>Open a pull request, or tell us where your proof is: <a href="/contribute/#lean-proof">both ways</a>' +
  (REPO
    ? `; <a href="${esc(REPO)}/blob/${esc(B.version.commit)}/lean/README.md">what the Lean files contain</a>`
    : "") +
  ".</li></ol>\n" +
  (mathlibTargets.length
    ? '<h3 id="targets-mathlib">With mathlib alone</h3>\n' +
      "<p>Number theory behind the image of J. These need no homotopy theory and have no statement in our files yet, " +
      `so writing the statement is part of the work.</p>\n${targetTable(mathlibTargets)}`
    : "");

const MORE =
  '<h2 id="more">More</h2>\n<ul>' +
  `<li><a href="${LEAN_PAGES.statements}">Every statement, by atlas</a>, and what has none.</li>` +
  `<li><a href="${LEAN_PAGES.definitions}">What the names mean</a>: the notions defined by hand, the companions on TauCeti, versions and checks.</li>` +
  `<li><a href="${LEAN_PAGES.elsewhere}">Formalizations elsewhere</a>: ${LEAN4.length} in Lean 4 that bear on the atlas, and ${OTHER_SYSTEMS.length} in ` +
  "other systems.</li></ul>" +
  `<template id="moved" data-moved="${esc(JSON.stringify(MOVED))}"></template>`;
const back = '<p class="legend"><a href="/lean/">Lean: what is proved, and what to prove next</a></p>';

page("/lean/", {
  title: "Lean 4 formalization of homotopy groups of spheres: roadmap",
  description:
    "Every statement of the atlases as Lean 4, on definitions built on mathlib and TauCeti: what is proved, what " +
    "is stated, and what is skipped and why.",
  sub: LEAN_SUB,
  sided: true,
  body:
    "<h1>Lean 4 formalization of homotopy groups of spheres: roadmap</h1>" +
    '<p class="lede">Every item of the atlases whose value is a term becomes a Lean 4 theorem, generated from the ' +
    'data and type-checked against mathlib and <a href="https://github.com/TauCetiProject/TauCeti">TauCeti</a>. ' +
    "The classical statements use real definitions: mathlib's homotopy groups of spheres and TauCeti's stable " +
    "stems. " +
    (nProofs
      ? `${nProofs} statements have a proof: ${nProofsClassical} classical ones, most of them with TauCeti's ` +
        "theorems, some with Freudenthal's suspension theorem, which is proved in this project, and " +
        `${nProofsGroups} about SU(n), SO(n), Sp(n) and G₂, ${nProofsC2} C₂-equivariant and ` +
        `${nProofsMotivic} motivic ones (the homotopy sheaves of 𝔾ₘ), ` +
        "also proved here; every other proof is still " +
        "<code>sorry</code>."
      : "Every proof is still <code>sorry</code>.") +
    " Neither mathlib nor TauCeti has 𝔸¹-homotopy theory, genuine C₂-equivariant homotopy or étale homotopy types, " +
    "so the notions of the motivic, C₂-equivariant and étale statements are defined in this project, on mathlib " +
    'and TauCeti. <a href="#covers">What a proof covers</a> is said below, and how a proof stands to a table that a ' +
    'program of the atlas computed <a href="/ext/explainer/#layers">in plain words</a>.</p>\n' +
    '<div class="tablewrap"><table><caption class="legend">Statements by atlas and kind of item (a map rule counts ' +
    'for the atlas it starts from)</caption><thead><tr><th scope="col">Atlas</th>' +
    ["entry", "table", "family", "rule", "map_rule"]
      .map((k) => `<th scope="col">${cap(KIND_WORDS[k][1])}</th>`)
      .join("") +
    '<th scope="col">Skipped</th></tr></thead><tbody>' +
    leanAtlases
      .map((aid) => {
        const sm = atlasSummary(LN, aid);
        return (
          `<tr><th scope="row"><a href="${leanAtlasUrl(aid)}">${atlasTag(aid)}</a></th>` +
          ["entry", "table", "family", "rule", "map_rule"].map((k) => `<td>${sm.kinds[k] || ""}</td>`).join("") +
          `<td>${sm.skipped || ""}</td></tr>`
        );
      })
      .join("") +
    '<tr><th scope="row">All atlases</th>' +
    ["entry", "table", "family", "rule", "map_rule"].map((k) => `<td>${LS.by_kind[k] || ""}</td>`).join("") +
    `<td>${LS.skipped}</td></tr></tbody></table></div>\n` +
    '<div class="cards lean-summary">\n' +
    `<div class="card"><h2><a href="#proved"><span class="num">${nProvedLean}</span> formally proved with Lean</a>` +
    "</h2><p>" +
    (LN.audited
      ? 'every one listed below, and as a file: <a href="/data/lean-proved.json" download><code>lean-proved.json</code></a>'
      : "this build has no audit of the proofs") +
    "</p></div>\n" +
    `<div class="card"><h2><a href="${LEAN_PAGES.statements}"><span class="num">${LS.statements - nProvedLean}</span> formalized ` +
    "with Lean, not proved yet</a></h2><p>" +
    (nProvedLean ? `of ${LS.statements} statements ` : "") +
    `in ${LS.files} files under <code>lean/AtlasOfSpheres/</code>; the proof is still <code>sorry</code></p></div>\n` +
    `<div class="card"><h2><a href="${LEAN_PAGES.statements}#skipped"><span class="num">${LS.skipped}</span> statement not formalized ` +
    `here</a></h2><p><a href="${LEAN_PAGES.statements}#skipped">` +
    Object.entries(LS.skipped_by_category)
      .map(([c, n]) => `${n} ${esc(LN.categories[c].replace(/ \(.*\)$/, ""))}`)
      .join("; ") +
    "</a></p></div>\n" +
    "</div>\n" +
    `${COVERS}\n${PROVED_SECTION}\n${conditionalSection(LEAN_STEMS)}\n` +
    `${TARGETS_SECTION}\n` +
    (provedTargets.length
      ? '<p id="targets-proved"><strong>Proved since they were chosen</strong> (' +
        `${plural(provedTargets.length, "target")}, no <code>sorry</code> by the audit): ` +
        Object.entries(Object.groupBy(provedTargets, (t) => t.item))
          .map(
            ([id, ts]) =>
              `${leanLink(id)}: ${ts
                .flatMap((t) => t.stmts)
                .map((s) => `<a href="${leanHref(id, leanAnchor(s.key))}"><code>${esc(s.decl)}</code></a>`)
                .join(", ")}`,
          )
          .join("; ") +
        '. In the JSON they stay, marked <code>"lean_proved": true</code>.</p>'
      : "") +
    "\n" +
    MORE,
});
const withoutPage = leanAtlases.filter((aid) => !hasLeanPage(LN, aid));
page(LEAN_PAGES.statements, {
  title: "Lean statements by atlas",
  description: `The ${LS.statements} Lean 4 statements of the Atlas of Spheres, atlas by atlas, and the items that have none, with the reason.`,
  body:
    `<h1>Lean statements by atlas</h1><p class="lede">${LS.statements} statements, ${nProvedLean} of them proved. An atlas's page lists its items; each ` +
    "item links to its own page, where the statements stand in full. The files are in the repository under " +
    `<code>lean/AtlasOfSpheres/</code>.</p>${back}\n<h2 id="by-atlas">By atlas</h2>\n<ul>` +
    leanAtlases
      .filter((aid) => hasLeanPage(LN, aid))
      .map(
        (aid) =>
          `<li><a href="${leanAtlasUrl(aid)}">${atlasTag(aid)}</a> <span class="legend">${plural(atlasSummary(LN, aid).statements, "statement")}</span></li>`,
      )
      .join("") +
    (mapRuleStmts.length
      ? `<li><a href="${LEAN_PAGES.maps}">Map rules</a> <span class="legend">${plural(mapRuleStmts.length, "statement")}</span></li>`
      : "") +
    "</ul>\n" +
    (withoutPage.length
      ? `<h3 id="few">Atlases with few statements or none</h3>\n<ul>${withoutPage.map(fewLine).join("")}</ul>\n`
      : "") +
    '<h2 id="skipped">Without a statement</h2>\n' +
    "<p>An item gets no statement where its value has no faithful Lean rendering yet. Nothing is dropped silently: " +
    "each case is listed with the reason the generator gave.</p>\n" +
    '<div class="tablewrap"><table><thead><tr><th scope="col">Item</th><th scope="col">Atlas</th>' +
    '<th scope="col">Why</th></tr></thead><tbody>' +
    Object.keys(LS.skipped_by_category)
      .map(
        (cat) =>
          `<tr><th scope="rowgroup" colspan="3">${esc(cap(LN.categories[cat]))} (${skipCount(cat)})</th></tr>` +
          LN.skipped
            .filter((s) => s.category === cat)
            .map(
              (s) =>
                `<tr><td>${leanLink(s.item)}` +
                (s.key !== s.item ? ` <code>${esc(s.key)}</code>` : "") +
                "</td><td>" +
                esc(plainLabel(atlases[s.atlas]?.label ?? s.atlas)) +
                `</td><td>${inline(s.reason, s.key)}</td></tr>`,
            )
            .join(""),
      )
      .join("") +
    "</tbody></table></div>\n" +
    (OPEN_VALUES.length
      ? '<h3 id="open-values">Open values</h3>\n' +
        `<p>${cap(plural(OPEN_VALUES.length, "value"))} of the atlas ${OPEN_VALUES.length === 1 ? "is" : "are"} open, ` +
        "with no bound that has a Lean statement: nothing is known of the group, or only its order, which we do not state in " +
        "Lean yet. They are counted as open, not among the statements that are missing above.</p>\n<ul>" +
        // one line per item: a table may state the orders of hundreds of groups (SPEC §3.5)
        Object.values(Object.groupBy(OPEN_VALUES, (s) => s.item))
          .map(
            ([s, ...more]) =>
              `<li>${leanLink(s.item)}` +
              (more.length ? `, ${more.length + 1} cells` : s.key !== s.item ? ` <code>${esc(s.key)}</code>` : "") +
              ` <span class="legend">(${esc(plainLabel(atlases[s.atlas]?.label ?? s.atlas))})</span></li>`,
          )
          .join("") +
        "</ul>\n"
      : ""),
});
for (const aid of leanAtlases) {
  const name = plainLabel(atlases[aid].label);
  if (!hasLeanPage(LN, aid)) {
    // its address stays (SPEC §9.15); the page comes back when a second item has a statement
    page(leanAtlasPath(aid), {
      title: `Lean statements: ${name}`,
      description:
        "Apart from map rules, this atlas has at most one item with a Lean 4 statement; the page forwards to its line in the list of all atlases.",
      canonical: LEAN_PAGES.statements,
      noindex: "follow",
      body:
        `<h1>Lean statements: ${esc(name)}</h1><p>Apart from map rules, at most one item of this atlas has a Lean statement. ` +
        `<a href="${leanAtlasUrl(aid)}">What it has, and why there is no more</a>.</p>` +
        `<template id="moved" data-page="${leanAtlasUrl(aid)}"></template>`,
    });
    continue;
  }
  page(leanAtlasPath(aid), {
    title: `Lean statements: ${name}`,
    description: `The Lean 4 statements of the atlas “${name}”, item by item, with how far each proof is.`,
    body: `<h1 id="atlas-${aid}">Lean statements: ${esc(name)}</h1><p class="legend"><a href="${LEAN_PAGES.statements}">All atlases</a></p>${atlasLean(aid)}`,
  });
}
page(LEAN_PAGES.maps, {
  title: "Lean statements: map rules",
  description:
    "What the maps between the atlases do, as Lean 4 statements about homomorphisms, with how far each proof is.",
  body:
    `<h1>Lean statements: map rules</h1><p class="legend"><a href="${LEAN_PAGES.statements}">All atlases</a></p>` +
    `<p id="map-rules">${plural(mapRuleStmts.length, "statement")} in ` +
    "<code>lean/AtlasOfSpheres/Maps.lean</code>: a rule states a property of a homomorphism between the cells' " +
    "groups. All the maps are real definitions, such as the stabilization <code>stabClassical</code>, TauCeti's " +
    "map into the colimit, or the stable complex realization <code>motivicComplexStable</code>.</p>\n" +
    mapRuleStmts
      .map(
        (s) =>
          `<details class="lean" id="${leanAnchor(s.key)}"><summary>${itemTitleText(s.item)} <span class="legend">` +
          `${esc(proofLabel(s))}</span></summary><p>${itemLink(s.item)}</p><pre>${esc(stmtCode(s, true))}</pre>` +
          "</details>",
      )
      .join("\n"),
});
page(LEAN_PAGES.definitions, {
  title: "Lean: what the names mean",
  description:
    "The notions the Lean statements of the Atlas of Spheres use beyond mathlib and TauCeti, the versions, and how the files are checked.",
  sided: true,
  body:
    `<h1>Lean: what the names mean</h1>${back}\n` +
    `${glossaryHtml()}\n` +
    (COMPS.length
      ? `<h2 id="companions">Companions: the values, on TauCeti's definitions</h2>\n` +
        "<p>A motivic statement is about homotopy sheaves, but the group it names is often one that TauCeti " +
        "defines over a field: the Grothendieck–Witt ring, the Witt ring, Milnor K-theory. A companion, written by " +
        `hand in <code>${esc(COMPS[0].file)}</code>, states that group alone and proves what the atlas says it is. ` +
        "It does not prove the motivic statement and never changes its proof status. Each companion is shown on " +
        "the pages of the items it backs.</p>\n" +
        '<div class="tablewrap"><table><thead><tr><th scope="col">Companion</th><th scope="col">Proof</th>' +
        '<th scope="col">Backs</th></tr></thead><tbody>' +
        COMPS.map(
          (c) =>
            `<tr><th scope="row"><code>${esc(c.name)}</code><br><span class="legend">` +
            leanDoc(c.text.match(/\*((?:`[^`]*`|[^*`])+)\*/)?.[1] ?? "", c.name) +
            `</span></th><td>${esc(proofShort({ ...c, proof: "edited" }))}</td>` +
            "<td>" +
            c.items.map((id) => `<a href="${itemUrl(id)}#${companionAnchor(c.name)}">${esc(id)}</a>`).join(", ") +
            "</td></tr>",
        ).join("") +
        "</tbody></table></div>"
      : "") +
    "\n" +
    '<h2 id="named">Notions named by hand</h2>\n' +
    "<p>Some entries also record, by hand, the mathlib notions a proof would need " +
    "(<code>lean.mathlib_targets</code>) and how far a human formalization has got.</p>\n" +
    '<div class="tablewrap"><table><thead><tr><th scope="col">Notion</th><th scope="col">Entries</th></tr>' +
    "</thead><tbody>" +
    Object.entries(B.lean_targets)
      .map(
        ([t, n]) =>
          `<tr id="t-${t}"><th scope="row"><code>${esc(t)}</code></th><td>${n}: ${leanEntries
            .filter((e) => (e.lean.mathlib_targets || []).includes(t))
            .map((e) => `${itemLink(e.id)} <span class="legend">(${esc(e.lean.status)})</span>`)
            .join(", ")}</td></tr>`,
      )
      .join("") +
    "</tbody></table></div>\n" +
    '<h2 id="toolchain">Toolchain and checks</h2>\n' +
    '<dl class="facts"><dt>Sources</dt><dd>the Lean files are generated into the repository under ' +
    "<code>lean/AtlasOfSpheres/</code>, public on GitHub since 8 December 2026 (each statement's page links its " +
    "file)</dd>\n" +
    `<dt>Lean</dt><dd><code>${esc(TC.lean_toolchain)}</code> (<code>lean/lean-toolchain</code>)</dd>\n` +
    `<dt>TauCeti</dt><dd><code>${esc(TC.tauceti)}</code>, commit <code>${esc(TC.tauceti_commit.slice(0, 12))}` +
    "</code> (<code>lean/lakefile.toml</code>), built from source; a nightly tag, moved by hand</dd>\n" +
    `<dt>mathlib</dt><dd>through TauCeti: <code>${esc(TC.mathlib)}</code>, commit <code>` +
    `${esc(TC.mathlib_commit.slice(0, 12))}</code> (<code>lean/lake-manifest.json</code>)</dd>\n` +
    "<dt>In sync with the data</dt><dd><code>scripts/sync_lean_stubs.py --check</code> in CI and before every " +
    "push: no statement missing, drifted or orphaned</dd>\n" +
    "<dt>Type-checked</dt><dd><code>lake build</code> in CI: every statement elaborates against mathlib, TauCeti " +
    "and this project's definitions; <code>sorry</code> is a warning, an error fails the build</dd>\n" +
    "<dt>Audit</dt><dd><code>scripts/sync_lean_stubs.py --status-from-lean</code>: <code>#print axioms</code> for " +
    "every declaration, classified as sorry or proved (with Lean's standard axioms only). " +
    (LN.audited
      ? "This build has the audit for " +
        Object.values(LS.audit).reduce((a, b) => a + b, 0) +
        ` of the ${LS.statements} statements: ` +
        Object.entries(LS.audit)
          .map(([k, n]) => `${n} ${esc(k)}`)
          .join(", ") +
        ' (each declaration with its axioms: <a href="/data/lean-audit.json"><code>/data/lean-audit.json</code></a>).'
      : "This build has no audit; the proof states above are read from the files.") +
    "</dd></dl>\n",
});
page(LEAN_PAGES.elsewhere, {
  title: "Formalizations of homotopy groups of spheres elsewhere",
  description:
    "What mathlib, other Lean projects and other proof systems have on the homotopy groups of spheres, and who works on what.",
  sub: subnav("Sections of this page", [
    [
      "Elsewhere",
      [
        ["#mathlib", "In Lean 4", plural(LEAN4.length, "effort")],
        ...(AGDA_AHEAD_HTML ? [["#agda-ahead", "Where Agda is ahead"]] : []),
        ["#other-hott", "Homotopy type theory", plural(IN_HOTT.length, "effort")],
        ["#other-lean", "Older Lean", plural(IN_OLD_LEAN.length, "effort")],
        ["#other-rest", "Other systems", plural(IN_OTHER.length, "effort")],
      ],
    ],
  ]),
  sided: true,
  body:
    `<h1>Formalizations elsewhere</h1>${back}\n` +
    '<h2 id="mathlib">In mathlib and on the way</h2>\n' +
    "<p>What mathlib and other Lean 4 projects already have that bears on the atlas, and who works on what: " +
    "recorded so that work can be coordinated, not duplicated. The end goal is every statement of the atlas " +
    "checked in Lean.</p>\n" +
    `${effortTable(LEAN4)}\n` +
    `${AGDA_AHEAD_HTML}\n` +
    '<h2 id="other-systems">Other proof systems</h2>\n' +
    `<p>${plural(OTHER_SYSTEMS.length, "effort")} outside Lean 4: <a href="#other-hott">${IN_HOTT.length} in ` +
    `homotopy type theory</a>, <a href="#other-lean">${IN_OLD_LEAN.length} in older versions of Lean</a>, <a ` +
    `href="#other-rest">${IN_OTHER.length} in other systems</a>.</p>\n` +
    '<h3 id="other-hott">HoTT</h3>\n' +
    "<p>Homotopy type theory proves facts about homotopy groups of spheres synthetically, from its own axioms for " +
    "types as spaces; the systems here are Cubical Agda, Agda, Coq/Rocq (with UniMath), Arend and Rzk. These " +
    "proofs do not port to mathlib directly, but they are worked-out formal arguments that a translation can " +
    "follow." +
    (AGDA_AHEAD_HTML
      ? ' What they have and Lean does not yet: <a href="#agda-ahead">where cubical Agda is ahead</a>.'
      : "") +
    "</p>\n" +
    `${effortTable(IN_HOTT, false, false)}\n` +
    '<h3 id="other-lean">Lean (also older Lean/mathlib versions)</h3>\n' +
    '<p>The efforts in Lean 4 are above, under <a href="#mathlib">In mathlib and on the way</a>. These are the ' +
    "older ones, in Lean 2 and Lean 3; most of them are homotopy type theory too.</p>\n" +
    `${effortTable(IN_OLD_LEAN, false, false)}\n` +
    '<h3 id="other-rest">Other</h3>\n' +
    "<p>Isabelle/HOL, HOL Light, Mizar, Metamath, and the certified parts of Kenzo.</p>\n" +
    `${effortTable(IN_OTHER, false, false)}\n` +
    `${effortsChecked(OTHER_SYSTEMS)}`,
});
writeLater.push(["data/lean-targets.json", JSON.stringify({ generated: B.version, targets: TARGETS_JSON }, null, 1)]);
