// /notes/history/works/: all works the atlas uses, by decade, the table behind the history at /notes/history/.
import { esc, inline } from "../../lib/md.mjs";
import { usesText } from "../../lib/works.mjs";
import { ESSAYS, essayUrl } from "../essays.mjs";
import { crumbsNav, refUrl } from "../links.mjs";
import { pageGraph } from "../jsonld.mjs";
import { page } from "../frame.mjs";
import { UNUSED, WORKS } from "../works.mjs";

const history = ESSAYS.find((e) => e.slug === "history");
const path = `${essayUrl(history)}works/`;
const title = "The works the atlas uses, by year";
const description =
  "Every work the Atlas of Spheres cites, from 1931 to 2026: what each one is used for, whether it is an original source " +
  "and whether we read it.";

const surnames = (r) => r.authors.map((a) => a.split(" ").at(-1)).join(", ");
const READING = { "not read": "not read", "no copy": "no copy found", "not recorded": "reading not recorded" };
const remarks = (r) =>
  [
    r.original && "original source",
    r.secondHand && "cited at second hand",
    READING[r.reading],
    r.told && "in the text",
  ]
    .filter(Boolean)
    .join(", ");
const table = (rows) =>
  '<div class="tablewrap"><table><thead><tr><th scope="col">Year</th><th scope="col">Work</th>' +
  '<th scope="col">What we use it for</th><th scope="col">Remarks</th></tr></thead><tbody>' +
  rows
    .map(
      (r) =>
        `<tr><td>${r.year}</td><td>${esc(surnames(r))}, <a href="${refUrl(r.id)}">${inline(r.title, r.id)}</a></td>` +
        `<td>${esc(usesText(r))}</td><td>${esc(remarks(r))}</td></tr>`,
    )
    .join("") +
  "</tbody></table></div>";

const decades = Map.groupBy(WORKS, (r) => Math.floor(r.year / 10) * 10);
const count = (f) => WORKS.filter(f).length;
const link = (r) => `<a href="${refUrl(r.id)}">${esc(surnames(r))} ${r.year}</a>`;

page(path, {
  title,
  description,
  sided: true,
  ld: pageGraph({
    path,
    title,
    description,
    trail: [
      ["Notes", "/notes/"],
      [history.title, essayUrl(history)],
      [title, null],
    ],
  }),
  body:
    crumbsNav('<a href="/notes/">Notes</a>', `<a href="${essayUrl(history)}">${esc(history.title)}</a>`, esc(title)) +
    `\n<h1>${esc(title)}</h1>\n` +
    `<p>The atlas uses ${WORKS.length} works. The <a href="${essayUrl(history)}">history</a> names ${count((r) => r.told)} of them; ` +
    "here are all, from the oldest to the newest. The table is made from the citations when the site is built.</p>\n" +
    "<p>“What we use it for” counts the items that cite the work: a value or table can fill one cell or some hundred, and a " +
    "correction can be one to the work or one that the work settles. “Original source” means that some item names the " +
    "work as the place where its result first appeared. Where nothing is said about reading, we read the work, often only at the places we cite; its page says " +
    `what was read. Years are years of print, so a preprint can be much older than its line; for a preprint that is not printed yet it is the year of the preprint.</p>\n` +
    [...decades].map(([d, rows]) => `<h2 id="y${d}">${d}s (${rows.length})</h2>\n${table(rows)}`).join("\n") +
    (UNUSED.length
      ? `\n<p>In our bibliography, but so far cited by nothing in the atlas: ${UNUSED.map(link).join(", ")}.</p>`
      : ""),
});
