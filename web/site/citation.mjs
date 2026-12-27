// The citation box.
import { esc } from "../lib/md.mjs";
import { bibText, citeMisc, citePlain } from "../assets/cite.js";
import { ORIGIN } from "./config.mjs";
import { B, refs, RELEASE, VDATE, VERSION } from "./bundle.mjs";
import { itemUrl } from "./links.mjs";
import { descText, metaText } from "./text.mjs";

// How to cite the atlas, a page or a cell (web/assets/cite.js): author, title, URL and DOI from CITATION.cff (the bundle's
// `citation`), release and commit of this build. The access date is the build's commit date in the HTML; app.js puts in
// the reader's today wherever an element carries data-accessed.
export const CIT = B.citation;
export const citeArgs = (key, title, path) => ({
  key,
  title,
  url: `${ORIGIN}${path}`,
  release: RELEASE,
  commit: VERSION,
  date: VDATE,
  accessed: VDATE,
});
/** Plain text (its formulas in Unicode, as in the page's title) and BibTeX of a citation, with copy buttons; `id` names the <pre>. */
export function citeBlock(id, args, what) {
  return (
    `<p class="cite-plain" id="${id}-txt" data-accessed="${esc(VDATE)}">${esc(citePlain(CIT, { ...args, title: descText(metaText(args.title)) }))}</p>` +
    `<pre id="${id}" data-accessed="${esc(VDATE)}">${esc(citeMisc(CIT, args))}</pre>` +
    `<p><button type="button" data-copy="${id}" hidden>Copy BibTeX of ${what}</button> <button type="button" ` +
    `data-copy="${id}-txt" hidden>Copy as text</button></p>`
  );
}
const BIB_TYPE = { article: "article", book: "book", incollection: "incollection", thesis: "phdthesis" };
export function refBibtex(r) {
  const f = [];
  const add = (k, v) => {
    if (v) f.push(`  ${k.padEnd(13)}= {${v}},`);
  };
  add("author", r.authors.map(bibText).join(" and "));
  add("title", `{${bibText(r.title)}}`);
  if (r.type === "article") {
    add("journal", bibText(r.venue));
    add("volume", r.volume);
    add("pages", r.pages ? r.pages.replace("–", "--") : "");
  }
  if (r.type === "book") {
    if (r.venue) add(/notes|series/i.test(r.venue) ? "series" : "publisher", bibText(r.venue));
    add("volume", r.volume);
  }
  if (r.type === "incollection") {
    add("booktitle", bibText(r.venue));
    add("volume", r.volume);
    add("pages", r.pages ? r.pages.replace("–", "--") : "");
  }
  if (r.type === "thesis") add("school", bibText(r.venue));
  add("year", String(r.year));
  add("doi", r.doi);
  if (r.arxiv) {
    add("eprint", r.arxiv);
    add("archiveprefix", "arXiv");
  }
  if (r.url && !r.doi && !r.arxiv) add("url", r.url);
  return `@${BIB_TYPE[r.type] || "misc"}{${r.id},\n${f.join("\n").replace(/,$/, "")}\n}`;
}
export function citeBox(it) {
  const cits = (it.citations || []).filter((c) => refs[c.ref]);
  const keys = [...new Set(cits.map((c) => c.ref))];
  const cmds = cits.map((c) => `\\cite${c.locator ? `[${c.locator}]` : ""}{${c.ref}}`).join("\n");
  const ms = cits.some((c) => /^ms\b/.test(c.locator || ""))
    ? '<p class="legend">“ms” locators are numbered as in Morel’s author manuscript; in the Springer edition its ' +
      'chapters 5–7 are chapters 6–8 (see <a href="/refs/#ref-Morel2012">References</a>).</p>'
    : "";
  return (
    "<h2>How to cite</h2>\n" +
    "<p>The mathematics belongs to its authors: cite the sources, with the locator where the statement is." +
    (keys.length ? "" : " This item has no source yet.") +
    "</p>\n" +
    `${ms}` +
    (keys.length
      ? `<pre id="cite-${it.id}">${esc(cmds)}</pre><pre id="srcbib-${it.id}">` +
        esc(keys.map((k) => refBibtex(refs[k])).join("\n\n")) +
        `</pre><p><button type="button" data-copy="srcbib-${it.id}" hidden>Copy BibTeX of the sources</button></p>`
      : "") +
    "\n" +
    "<p>To point readers to this page of the atlas as well (release, commit and the day you read it):</p>\n" +
    citeBlock(`bib-${it.id}`, citeArgs(`spheres:${it.id}`, it.title, itemUrl(it.id)), "this page")
  );
}
