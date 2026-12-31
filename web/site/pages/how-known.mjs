// /how-known/: which values rest on a computer calculation and which on argument alone (SPEC §9.18a). The text is
// web/content/how-known.md; the counts come from scripts/how_known.py (build/how-known.json), what a work or an item of ours
// says about programs from web/content/how-known.json. An example that is no longer in its class stops the build.
import { readFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { blocks, inline, tex } from "../../lib/md.mjs";
import { atlases, B, refs } from "../bundle.mjs";
import { BUNDLE, ROOT } from "../config.mjs";
import { page } from "../frame.mjs";
import { pageGraph } from "../jsonld.mjs";
import { atlasPath, itemLink, refUrl, shortRef } from "../links.mjs";
import { fmtN } from "../text.mjs";

const PATH = "/how-known/";
const COUNTED = JSON.parse(readFileSync(join(dirname(BUNDLE), "how-known.json"), "utf8"));
const KNOWN = JSON.parse(readFileSync(join(ROOT, "web/content/how-known.json"), "utf8"));
const fail = (why) => {
  throw new Error(`how-known: ${why}`);
};

// the classes in the order of the table: name, name over a column
const CLASSES = {
  lean: ["Checked by Lean", "Lean"],
  printed: ["In the literature, no program named", "Literature, no program named"],
  printed_program: ["In the literature, with a program", "Literature, with a program"],
  ours: ["Concluded by the atlas, by argument", "Atlas, by argument"],
  ours_from_program: ["Concluded by the atlas, from programs of others", "Atlas, from programs of others"],
  ours_program: ["Computed by the atlas", "Computed by the atlas"],
  not_recorded: ["Not recorded", "Not recorded"],
};
if (COUNTED.unsorted.length)
  fail(
    `${COUNTED.unsorted.join(", ")}: concluded by us, the text names a program; say in how-known.json if the value needs it`,
  );
const KEYS = Object.keys(CLASSES);
const sum = (xs) => xs.reduce((a, b) => a + b, 0);
const ROWS = B.atlases.map((a) => [a.id, COUNTED.counts[a.id] ?? fail(`no counts for ${a.id}`)]);
for (const [aid, n] of ROWS)
  if (Object.keys(n).sort().join() !== [...KEYS].sort().join()) fail(`${aid} has other classes than the page`);
const total = Object.fromEntries(KEYS.map((k) => [k, sum(ROWS.map(([, n]) => n[k]))]));
const all = sum(Object.values(total));
const percent = (n) => {
  const p = (100 * n) / all;
  return p < 1 ? "under 1%" : `${Math.round(p)}%`;
};

const num = (n) => `<td>${n ? fmtN(n) : "–"}</td>`;
const table = (head, rows, cls = "") =>
  `<div class="tablewrap"><table${cls}><thead><tr>${head.map((h) => `<th scope="col">${h}</th>`).join("")}</tr></thead>` +
  `<tbody>${rows.join("")}</tbody></table></div>`;

const summary =
  "<ul>" +
  KEYS.map((k) => `<li><strong>${fmtN(total[k])}</strong> (${percent(total[k])}): ${CLASSES[k][0]}</li>`).join("") +
  "</ul>";

const row = (name, n) =>
  `<tr><th scope="row">${name}</th>${KEYS.map((k) => num(n[k])).join("")}${num(sum(Object.values(n)))}</tr>`;
const byAtlas = table(
  ["Atlas", ...KEYS.map((k) => CLASSES[k][1]), "All"],
  [
    ...ROWS.map(([aid, n]) => row(`<a href="${atlasPath(aid)}">${inline(atlases[aid].label, aid)}</a>`, n)),
    row("All", total),
  ],
  ' class="pg-numbers pg-how"',
);

const examples =
  "<ul>" +
  KEYS.map((k) => {
    const e = KNOWN.examples[k] ?? fail(`no example for ${k}`);
    const c = COUNTED.examples[`${e.atlas} ${e.cell}`] ?? fail(`the example ${e.atlas} ${e.cell} has no value`);
    if (c.class !== k) fail(`the example ${e.atlas} ${e.cell} is in the class ${c.class}, not ${k}`);
    const href = new URL(c.url);
    return (
      `<li><strong>${CLASSES[k][0]}:</strong> <a href="${href.pathname}${href.hash}">${tex(c.group)}</a> ` +
      `${tex(`\\cong ${c.tex}`)}. ${inline(e.text, `example ${k}`)}</li>`
    );
  }).join("") +
  "</ul>";

const most = (counts, ids) => ids.filter((id) => counts[id]).sort((a, b) => counts[b] - counts[a] || (a < b ? -1 : 1));
const work = (id) =>
  `<th scope="row"><a href="${refUrl(id)}">${shortRef(refs[id])}</a>, ${inline(refs[id].title, id)}</th>`;
const otherWorks = most(COUNTED.programs, Object.keys(KNOWN.works));
const others = table(
  ["Work", "What it says", "Groups"],
  otherWorks.map(
    (id) => `<tr>${work(id)}<td>${inline(KNOWN.works[id].where, `work ${id}`)}</td>${num(COUNTED.programs[id])}</tr>`,
  ),
);
const own = table(
  ["Result", "What it needs", "Compared with", "Groups"],
  most(COUNTED.programs, Object.keys(KNOWN.items)).map((id) => {
    const r = KNOWN.items[id];
    return (
      `<tr><th scope="row">${itemLink(id)}</th><td>${inline(r.why, id)}</td>` +
      `<td>${r.checked ? inline(r.checked, id) : "nothing recorded"}</td>${num(COUNTED.programs[id])}</tr>`
    );
  }),
);
const missingWorks = most(COUNTED.missing, Object.keys(COUNTED.missing));
const missing = table(
  ["Work", "Groups"],
  missingWorks.map((id) => `<tr>${work(id)}${num(COUNTED.missing[id])}</tr>`),
);

const TITLE = "How the values are known";
const DESCRIPTION =
  "Which homotopy groups in the Atlas of Spheres rest on a computer calculation, which on argument alone, and for which this " +
  "is not recorded, atlas by atlas.";
page(PATH, {
  title: TITLE,
  searchTitle: "Computer calculation or proof: how the groups are known",
  description: DESCRIPTION,
  sided: true,
  text: true,
  ld: pageGraph({ path: PATH, title: TITLE, description: DESCRIPTION, trail: [[TITLE, null]] }),
  body: blocks(readFileSync(join(ROOT, "web/content/how-known.md"), "utf8"), "how-known", {
    all: fmtN(all),
    lean_nonzero: fmtN(COUNTED.lean.nonzero),
    lean_zero: fmtN(COUNTED.lean.zero),
    lean_localized: fmtN(COUNTED.lean.localized),
    not_recorded: fmtN(total.not_recorded),
    open: fmtN(sum(Object.values(COUNTED.open))),
    works_n: fmtN(Object.keys(KNOWN.works).length),
    missing_n: fmtN(missingWorks.length),
    summary: { html: summary },
    table: { html: byAtlas },
    examples: { html: examples },
    others: { html: others },
    own: { html: own },
    missing: { html: missing },
  }),
});
