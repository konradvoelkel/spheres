// /maps/: the maps between the atlases, a line each, and the exact sequences; /maps/<id>/: a map with its example, its rules
// and its sources (SPEC §13.50).
import { esc, inline } from "../../lib/md.mjs";
import { leanAnchor, proofShort } from "../../lib/lean.mjs";
import { WRITE } from "../config.mjs";
import { B, bases, LEAN_BY, maps, V } from "../bundle.mjs";
import { dataDate } from "../dates.mjs";
import { metaText, plural } from "../text.mjs";
import { atlasPath, atlasTag, atlasWords, crumbsNav, homotopyGroups, itemLink, mapUrl, titleHtml } from "../links.mjs";
import { afterParen, PROP_LABEL, statusBadge, verifBadge } from "../badges.mjs";
import { citeList, uncheckedNote } from "../sources.mjs";
import { contribLinks } from "../contribute.mjs";
import { foldAll, foldRow, page, subnav } from "../frame.mjs";
import { CONCEPT_MAP, FLOOR_MAP } from "../concept-map.mjs";
import { exampleHtml } from "../map-examples.mjs";
import { isSphereAtlas } from "../../lib/signs.mjs";
import { pageGraph } from "../jsonld.mjs";

const rulesOn = (map) => B.map_rules.filter((r) => r.map === map);
// The maps by what they do; one without a place here goes to the last group.
const GROUPS = [
  [
    "realization",
    "Realization",
    "From varieties to spaces: take the complex points, the real points, or both with complex conjugation.",
    [
      "complex_unstable",
      "complex_stable",
      "real_unstable",
      "real_stable",
      "c2_unstable_realization",
      "c2_stable_realization",
      "etale_unstable",
      "complex_msl",
      "complex_mspin",
      "complex_msp",
      "complex_mexc",
      "c2_msl",
      "c2_mspin",
      "c2_msp",
      "c2_mexc",
    ],
  ],
  [
    "stabilization",
    "Stabilization",
    "From the groups of one sphere to the stable groups, by suspending again and again.",
    ["stab_classical", "stab_motivic", "stab_c2"],
  ],
  [
    "fixed-points",
    "Forgetting the action and taking fixed points",
    "The two ways from $C_2$-equivariant to classical homotopy theory.",
    [
      "underlying_c2_unstable",
      "underlying_c2_stable",
      "fixed_points_c2_unstable",
      "fixed_points_c2_stable",
      "underlying_c2su",
      "underlying_c2spin",
      "underlying_c2sp",
      "underlying_c2exc",
      "fixed_points_c2su",
      "fixed_points_c2sp",
    ],
  ],
  [
    "localization",
    "Completing and inverting",
    "One part of a group is kept and the rest is dropped.",
    ["completion", "eta_periodization"],
  ],
  [
    "spectra",
    "From the sphere spectrum to other spectra",
    "The unit of a ring spectrum sends the stable stems to its homotopy groups. An element whose image is not zero is not zero.",
    [
      "unit_ko",
      "unit_ku",
      "unit_tmf",
      "unit_k1_2",
      "unit_k1_3",
      "unit_k1_5",
      "unit_k1_7",
      "complexification",
      "tmf_to_ko",
      "unit_kq",
      "forgetful_kq",
    ],
  ],
  [
    "groups",
    "Between the groups acting on spheres, and to the spheres",
    "Evaluation at a vector, the J-homomorphism, inclusions and coverings. The other real forms of the groups are in a [table](/real-forms/).",
    [],
  ],
];
const placed = new Set(GROUPS.flatMap(([, , , ids]) => ids));
const mapsIn = (ids) => (ids.length ? ids.map((id) => maps[id]) : V.maps.filter((m) => !placed.has(m.id)));
const MAPS_SUB = subnav("Sections of this page", [
  [
    "Page",
    [
      ["#floors", "Floor by floor", ""],
      ["#examples", "The maps by example", ""],
      ["#carried", "Copied values", ""],
      ["#maps", "Maps", `${plural(V.maps.length, "map")}, ${plural(B.map_rules.length, "rule")}`],
      ...GROUPS.map(([id, title, , ids]) => [`#maps-${id}`, title, plural(mapsIn(ids).length, "map")]),
      ["#sequences", "Exact sequences", plural(B.sequences.length, "sequence")],
    ],
  ],
]);
// The first classes over the real numbers under the two realizations. The signature and η ↦ −2: afw_real_mw_line, with
// Asok–Fasel–Williams 2020, Proposition 3.1.3; ρ: a unit, as inverting it gives the real realization (Bachmann 2018).
const ROWS = [
  ["$\\langle1\\rangle$, the form $x^2$", "$1$", "$1$"],
  ["$\\langle-1\\rangle$, the form $-x^2$", "$1$", "$-1$"],
  ["$h=\\langle1\\rangle+\\langle-1\\rangle$", "$2$", "$0$"],
  ["$\\eta$, the Hopf map", "$\\eta$, order $2$", "$-2$"],
  ["$\\rho$, the unit $-1$", "$0$", "$\\pm1$"],
];
const floorsSection = () =>
  '<h2 id="floors">Floor by floor</h2><p>Each homotopy theory has a floor, and the same kind of space stands in the same place ' +
  "on each of them. A map from one theory to another goes straight down; on a floor, a group goes to the spheres it acts on, " +
  "and these to the stable spheres. From the C₂ floor two maps go down: forget the action, or take the fixed points. On the classical floor the stable spheres " +
  "map on to the spectra ko, ku and tmf and to the K(1)-local spheres.</p>" +
  "<p>Under a split group stands its group of complex points with complex conjugation, a compact group with an involution, and " +
  `under that the compact group alone.</p>${FLOOR_MAP}`;
const examplesSection = () =>
  '<h2 id="examples">The maps by example</h2>' +
  `<p>${inline(
    "Over $\\mathbb{R}$ a class has a complex realization, on the complex points, and a real realization, on the real points. " +
      "In degree $0$ the classes are quadratic forms, $\\pi_{0,0}=\\mathrm{GW}(\\mathbb{R})=\\mathbb{Z}^2$; the first map is the " +
      "rank, the second the signature. The Hopf map $\\eta\\in\\pi_{1,1}$ goes to $\\pi^s_1$ and $\\pi^s_0$, the class " +
      "$\\rho\\in\\pi_{-1,-1}$ to $\\pi^s_{-1}=0$ and $\\pi^s_0$.",
    "examples",
  )}</p>` +
  '<div class="tablewrap"><table class="map-examples"><thead><tr><th scope="col">Class over ℝ</th>' +
  '<th scope="col">Complex</th><th scope="col">Real</th></tr></thead><tbody>' +
  ROWS.map(
    ([c, ...cells]) =>
      `<tr><th scope="row">${inline(c, "examples")}</th>${cells.map((x) => `<td>${inline(x, "examples")}</td>`).join("")}</tr>`,
  ).join("") +
  `</tbody></table></div><p>${inline(
    "The relation $\\eta h=0$ becomes $2\\eta=0$ on complex points and $-2\\cdot0=0$ on real points. ",
    "examples",
  )}<span class="legend">From: ${itemLink("afw_real_mw_line")} and the sources of ` +
  '<a href="/maps/real_stable/">real realization</a>.</span></p>' +
  `<p>${inline(
    "Both realizations over $\\mathbb{R}$ pass through $C_2$-equivariant homotopy theory. The complex points carry complex " +
      "conjugation; forgetting it gives complex realization, and its fixed points give real realization.",
    "examples",
  )}</p>` +
  `<p>${inline(
    "Suspension: $\\pi_3(S^2)=\\mathbb{Z}\\to\\pi^s_1=\\mathbb{Z}/2$ is onto, and " +
      "$\\pi_6(S^3)=\\mathbb{Z}/12\\to\\pi^s_3=\\mathbb{Z}/24$ is one-to-one with image of index $2$ " +
      "([why](/maps/stab_classical/)). The page of each map has an example of its own.",
    "examples",
  )}</p>\n`;
const carriedSection = () =>
  '<h2 id="carried">Copied values</h2><p>Where a map is a proved isomorphism, the atlas copies a value known on one side to the ' +
  "other and marks it ↔. An isomorphism that holds only after completion at a prime, or after rationalization, copies the " +
  "completed or rationalized value: across a 2-complete isomorphism ℤ/24 arrives as ℤ/8, marked ∧₂. An isomorphism under a " +
  "condition in words, such as “after completion at 2 and η”, is shown and copies nothing. An ℓ-completion copies forward " +
  "only: a group A becomes A ⊗ ℤ<sub>ℓ</sub>.</p>\n";
// Exact sequences (SPEC §13.33): three groups that follow one another, then again with the parameters shifted.
const sequencesSection = () =>
  '\n<h2 id="sequences">Exact sequences</h2><p>Three maps in a row, each with the image of the one before it as its ' +
  "kernel. The build checks every place whose three groups are known: rank, order, exponent and number of generators " +
  "must be possible there. Where both neighbours of a group are 0 the group is 0, and a map between two zeros is an " +
  "isomorphism and carries a value. Where a sequence leaves an extension, the atlas does not choose one; the drawer " +
  `of an open cell says what its neighbours leave.</p>${foldAll}` +
  B.sequences
    .map((q) =>
      foldRow({
        id: `sequence-${q.id}`,
        h: "h3",
        title: titleHtml(q),
        tags: [...new Set(q.terms.map((t) => t.atlas))].map((a) => atlasTag(a, q.id)).join(" "),
        body:
          `<p>${inline(`$${q.tex}$`, q.id)}</p><p>${inline(q.statement, q.id)}</p>` +
          (q.sketch ? `<p>${inline(q.sketch, q.id)}</p>` : "") +
          `<dl class="facts"><dt>Where</dt><dd><code>${esc(q.where)}</code></dd>` +
          (q.localization ? `<dt>After</dt><dd>completion at ${esc(q.localization.at)}</dd>` : "") +
          `<dt>Places</dt><dd>${q.places}</dd></dl>` +
          `${citeList(q.citations, q.id)}<p>${statusBadge(q.status)} ${verifBadge(q.verification)}</p>`,
      }),
    )
    .join("");
const ruleRow = (r, open) =>
  foldRow({
    open,
    id: `rule-${r.id}`,
    h: "h3",
    title: titleHtml(r),
    tags: `${PROP_LABEL[r.property]}${esc(afterParen(r))}${r.status === "proved" ? "" : ` ${statusBadge(r.status)}`}`,
    body:
      `<p>${inline(r.statement, r.id)}</p>${uncheckedNote(r.citations)}<dl class="facts">` +
      `<dt>Where</dt><dd><code>${esc(r.where)}</code></dd>` +
      `<dt>Property</dt><dd>${PROP_LABEL[r.property]}` +
      (r.image_in ? `, n = <code>${esc(r.image_in.multiple)}</code>` : "") +
      `${esc(afterParen(r))}</dd><dt>Cells</dt><dd>${r.edge_count}</dd>` +
      (LEAN_BY.statements[r.id]
        ? `<dt>Lean</dt><dd><a href="/lean/statements/maps/#${leanAnchor(r.id)}">Lean statement</a> <span ` +
          `class="legend">(${esc(proofShort(LEAN_BY.statements[r.id][0]))})</span></dd>`
        : "") +
      "</dl>" +
      `${citeList(r.citations, r.id)}<p>${statusBadge(r.status)} ${verifBadge(r.verification)}</p>` +
      contribLinks({ item: r.id }),
  });
/** A map's line: its atlases, and what the rules on its page say of it. */
const mapLine = (m) => {
  const found = rulesOn(m.id);
  const known = [...new Set(found.map((r) => PROP_LABEL[r.property]))].join(", ");
  return (
    `<li id="map-${m.id}"><a href="${mapUrl(m.id)}">${inline(m.label, m.id)}</a> ` +
    `<span class="legend">${atlasTag(m.from, m.id)} → ${atlasTag(m.to, m.id)}<br>` +
    `${found.length ? `${plural(found.length, "rule")}: ${esc(known)}` : "no rule for a whole region of cells yet"}</span></li>`
  );
};
// The rules stood on /maps/ until 2026-12-23. An id may begin another one, so the longer ids come first.
const MOVED = [
  ...B.map_rules.map((r) => [`rule-${r.id}`, mapUrl(r.map)]),
  ...V.maps.map((m) => [`rules-${m.id}`, mapUrl(m.id)]),
].sort((a, b) => b[0].length - a[0].length);
page("/maps/", {
  sub: MAPS_SUB,
  sided: true,
  title: "Maps between atlases",
  description:
    "What realization, stabilization, fixed points and completion do to homotopy groups of spheres, with an example for " +
    "each map and what is known about it.",
  body:
    '<h1>Maps between atlases</h1><p class="lede">A map takes a homotopy group in one theory to a group in another. ' +
    "Each map has a page that says what it does, with an example, and where it is known to be an isomorphism, onto or " +
    `one-to-one.</p>${CONCEPT_MAP}${floorsSection()}${examplesSection()}${carriedSection()}` +
    '<h2 id="maps">Maps</h2><p id="map-rules">A rule says what is known about a map on a region of cells.</p>' +
    GROUPS.map(
      ([id, title, text, ids]) =>
        `<h3 id="maps-${id}">${title}</h3><p>${inline(text, id)}</p><ul class="item-lines">${mapsIn(ids).map(mapLine).join("")}</ul>`,
    ).join("") +
    "\n" +
    sequencesSection() +
    `<template id="moved" data-moved="${esc(JSON.stringify(MOVED))}"></template>`,
});

const FEW = 3; // so many rules stand open on a map's page
for (const [groupId, group, , ids] of GROUPS)
  for (const m of mapsIn(ids)) {
    const path = mapUrl(m.id);
    const found = rulesOn(m.id);
    const label = metaText(m.label);
    // two atlases of spheres share the words "homotopy groups of spheres"
    const from = isSphereAtlas(m.from) && isSphereAtlas(m.to) ? atlasWords(m.from) : homotopyGroups(m.from);
    const title =
      m.from === m.to ? `${label}: ${atlasWords(m.from)}` : `${label}: ${atlasWords(m.from)} to ${atlasWords(m.to)}`;
    const to =
      !isSphereAtlas(m.from) && !isSphereAtlas(m.to)
        ? `those of the ${atlasWords(m.to)}`
        : `the ${homotopyGroups(m.to)}`;
    const between = m.from === m.to ? `for the ${from}` : `from the ${from} to ${to}`;
    const whole = `${label}, ${between}: an example, what is known.`;
    const description = whole.length <= 160 ? whole : `${label}, ${between}.`; // two long names
    page(path, {
      title,
      description,
      lastmod: dataDate([m, ...found]),
      narrow: true,
      script: WRITE,
      ld: pageGraph({
        path,
        title,
        description,
        trail: [
          ["Maps", "/maps/"],
          [title, null],
        ],
      }),
      body:
        crumbsNav('<a href="/maps/">Maps</a>', `<a href="/maps/#maps-${groupId}">${group}</a>`, inline(m.label, m.id)) +
        `\n<h1>${inline(m.label, m.id)}</h1>\n` +
        `<p>From <a href="${atlasPath(m.from)}">${atlasTag(m.from, m.id)}</a> to <a href="${atlasPath(m.to)}">` +
        `${atlasTag(m.to, m.id)}</a>. Exists over: ` +
        (m.bases
          ? m.bases.map((b) => inline(bases[b]?.label || b, m.id)).join(", ")
          : m.requires_property
            ? esc(m.requires_property.replace("_", " "))
            : "every base") +
        `.</p><p>${inline(m.description || "", m.id)}</p>${exampleHtml(m.id)}` +
        `<h2 id="rules-${m.id}">What is known about it</h2>` +
        (found.length
          ? `<p>${found.length === 1 ? "One rule, for a region of cells." : `${found.length} rules, each for a region of cells.`}</p>${found.length > FEW ? foldAll : ""}` +
            found.map((r) => ruleRow(r, found.length <= FEW)).join("")
          : "<p>No rule for a whole region of cells is recorded yet.</p>") +
        `<h2 id="sources">Sources for the map</h2>${citeList(m.citations, m.id)}<p>${verifBadge(m.verification)}</p>`,
    });
  }
