// /maps/: the maps between the atlases and their rules.
import { esc, inline } from "../../lib/md.mjs";
import { leanAnchor, proofShort } from "../../lib/lean.mjs";
import { WRITE } from "../config.mjs";
import { atlases, B, bases, LEAN_BY, maps, V } from "../bundle.mjs";
import { plainLabel, plural } from "../text.mjs";
import { atlasPath, atlasTag, titleHtml } from "../links.mjs";
import { afterParen, PROP_LABEL, statusBadge, verifBadge } from "../badges.mjs";
import { citeList, uncheckedNote } from "../sources.mjs";
import { contribUrl, votes } from "../contribute.mjs";
import { foldAll, foldRow, page, subnav } from "../frame.mjs";
import { CONCEPT_MAP } from "../concept-map.mjs";

const rulesOn = (map) => B.map_rules.filter((r) => r.map === map);
const MAPS_SUB = subnav("Sections of this page", [
  [
    "Page",
    [
      ["#maps", "Maps", plural(V.maps.length, "map")],
      ["#map-rules", "Map rules", plural(B.map_rules.length, "rule")],
      ["#sequences", "Exact sequences", plural(B.sequences.length, "sequence")],
    ],
  ],
  [
    "Rules on",
    V.maps
      .filter((m) => rulesOn(m.id).length)
      .map((m) => [
        `#rules-${m.id}`,
        esc(plainLabel(m.label)),
        (/_stable|stable_|^eta/.test(m.id) ? "stable, " : /_unstable|unstable_/.test(m.id) ? "unstable, " : "") +
          `${rulesOn(m.id).length}`,
      ]),
  ],
]);
// Exact sequences (SPEC §13.33): three groups that follow one another, then again with the parameters shifted.
const sequencesSection = () =>
  '\n<h2 id="sequences">Exact sequences</h2><p>Three maps in a row, each with the image of the one before it as its ' +
  "kernel. The build checks every place whose three groups are known: rank, order, exponent and number of generators " +
  "must be possible there. Where both neighbours of a group are 0 the group is 0, and a map between two zeros is an " +
  "isomorphism and carries a value. Where a sequence leaves an extension, the atlas does not choose one; the drawer " +
  "of an open cell says what its neighbours leave.</p>" +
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
page("/maps/", {
  sub: MAPS_SUB,
  sided: true,
  title: "Maps between atlases",
  description:
    "Realizations, stabilization, fixed points and completion between the atlases, with what is known about each.",
  body:
    `<h1>Maps between atlases</h1>${CONCEPT_MAP}<p class="lede">Each map sends a cell of one atlas to a cell of ` +
    "another; the target is computed from the indices. What is known about a map on a cell is recorded by a map " +
    "rule (a whole region) or by an entry (one cell). A proved isomorphism without qualifier carries values " +
    "across. One that holds after a completion at a prime or after rationalization carries them too, brought to " +
    "that localization first: across a 2-complete isomorphism ℤ/24 arrives as the 2-complete ℤ/8, marked ∧₂. One " +
    "with a qualifier in words (for instance after completion at 2 and η) is shown but never used to transport a " +
    "value. A proved ℓ-completion carries a value forward only, completed: a group A becomes A ⊗ ℤ<sub>ℓ</sub>.</p>\n" +
    `${foldAll}<h2 id="maps">Maps</h2>` +
    V.maps
      .map((m) =>
        foldRow({
          id: `map-${m.id}`,
          title: inline(m.label, m.id),
          tags: `${atlasTag(m.from, m.id)} → ${atlasTag(m.to, m.id)}`,
          body:
            `<p><a href="${atlasPath(m.from)}">${inline(atlases[m.from].label, m.id)}</a> → <a href="` +
            `${atlasPath(m.to)}">${inline(atlases[m.to].label, m.id)}</a>` +
            (rulesOn(m.id).length
              ? ` · <a href="#rules-${m.id}">${plural(rulesOn(m.id).length, "map rule")}</a>`
              : "") +
            `</p><p>${inline(m.description || "", m.id)}</p>` +
            "<p>Exists over: " +
            (m.bases
              ? m.bases.map((b) => inline(bases[b]?.label || b, m.id)).join(", ")
              : m.requires_property
                ? esc(m.requires_property.replace("_", " "))
                : "every base") +
            ".</p>" +
            `${citeList(m.citations, m.id)}<p>${verifBadge(m.verification)}</p>`,
        }),
      )
      .join("") +
    "\n" +
    '<h2 id="map-rules">Map rules</h2><p>What is known about a map on a whole region of cells, by map.</p>' +
    V.maps
      .filter((m) => rulesOn(m.id).length)
      .map(
        (m) =>
          `<h3 id="rules-${m.id}">${inline(m.label, m.id)} <span class="tags">${atlasTag(m.from, m.id)} → ` +
          `${atlasTag(m.to, m.id)}</span></h3>` +
          rulesOn(m.id)
            .map((r) => {
              const prop = `${PROP_LABEL[r.property]}${esc(afterParen(r))}`;
              return foldRow({
                id: `rule-${r.id}`,
                h: "h4",
                title: titleHtml(r),
                tags: `${prop}${r.status === "proved" ? "" : ` ${statusBadge(r.status)}`}`,
                body:
                  `<p>${inline(r.statement, r.id)}</p>${uncheckedNote(r.citations)}<dl class="facts"><dt>Map</dt><dd><a href="#map-${r.map}">` +
                  `${inline(maps[r.map].label, r.id)}</a></dd><dt>Where</dt><dd><code>${esc(r.where)}</code></dd>` +
                  `<dt>Property</dt><dd>${PROP_LABEL[r.property]}` +
                  (r.image_in ? `, n = <code>${esc(r.image_in.multiple)}</code>` : "") +
                  `${esc(afterParen(r))}</dd><dt>Cells</dt><dd>${r.edge_count}</dd>` +
                  (LEAN_BY.statements[r.id]
                    ? `<dt>Lean</dt><dd><a href="/lean/#${leanAnchor(r.id)}">Lean statement</a> <span ` +
                      `class="legend">(${esc(proofShort(LEAN_BY.statements[r.id][0]))})</span></dd>`
                    : "") +
                  "</dl>" +
                  `${citeList(r.citations, r.id)}<p>${statusBadge(r.status)} ${verifBadge(r.verification)}</p>` +
                  (WRITE
                    ? `<p>${votes(r.id)} <a href="${esc(contribUrl({ item: r.id }))}">Add information</a></p>`
                    : ""),
              });
            })
            .join(""),
      )
      .join("") +
    sequencesSection(),
  script: true,
});
