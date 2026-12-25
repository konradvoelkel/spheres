// /notes/<slug>/: the essays, texts in web/content/essays/.
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { blocks, esc, inline, tex } from "../../lib/md.mjs";
import { exponentInJ, factorsOfJ, orderOfJ } from "../../lib/image-of-j.mjs";
import { ROOT } from "../config.mjs";
import { NOTES_BY_ID, refs } from "../bundle.mjs";
import { ESSAYS, essayUrl } from "../essays.mjs";
import { stemUrl } from "../group-index.mjs";
import { crumbsNav, noteUrl } from "../links.mjs";
import { refLinks } from "../sources.mjs";
import { pageGraph } from "../jsonld.mjs";
import { page } from "../frame.mjs";

const stemLink = (k) => (stemUrl(k) ? `<a href="${stemUrl(k)}">${k}</a>` : String(k));
/** The orders of the image of J in the stems 3 to 47, with their factors. */
const ordersTable = () => {
  const ns = [...Array(12).keys()].map((i) => i + 1);
  const factors = (n) =>
    factorsOfJ(n)
      .map(([p, e]) => (e > 1 ? `${p}^{${e}}` : p))
      .join("\\cdot ");
  return (
    '<div class="tablewrap"><table><thead><tr><th scope="col">Stem</th><th scope="col">Order of the image</th>' +
    '<th scope="col">Factors</th></tr></thead><tbody>' +
    ns
      .map((n) => `<tr><td>${stemLink(4 * n - 1)}</td><td>${orderOfJ(n)}</td><td>${tex(factors(n), false, "essays")}</td></tr>`)
      .join("") +
    "</tbody></table></div>"
  );
};
/** The "rulers": for each prime a column of dots over the stem 4n − 1, one for each factor p of the order. */
const ruler = () => {
  const N = 27;
  const X = (n) => 44 + (n - 1) * 24;
  const STEP = 11;
  let y = 8;
  let s = "";
  for (const p of [2, 3, 5, 7]) {
    const most = Math.max(...Array.from({ length: N }, (_, i) => exponentInJ(p, i + 1)));
    const base = y + most * STEP;
    s += `<text x="4" y="${base + 4}">p = ${p}</text>`;
    for (let n = 1; n <= N; n++) {
      const e = exponentInJ(p, n);
      if (!e) continue;
      if (e > 1) s += `<line x1="${X(n)}" y1="${base}" x2="${X(n)}" y2="${base - (e - 1) * STEP}"/>`;
      for (let j = 0; j < e; j++) s += `<circle cx="${X(n)}" cy="${base - j * STEP}" r="3"/>`;
    }
    y = base + 16;
  }
  for (let n = 1; n <= N; n += 2) s += `<text x="${X(n)}" y="${y + 8}" text-anchor="middle">${4 * n - 1}</text>`;
  const W = X(N) + 16;
  return (
    `<figure class="j-ruler"><div class="tablewrap"><svg viewBox="0 0 ${W} ${y + 16}" width="${W}" height="${y + 16}" role="img" ` +
    'aria-label="The powers of 2, 3, 5 and 7 in the order of the image of J, for the stems 3 to 107">' +
    `${s}</svg></div><figcaption class="legend">The image of J in the stems 3, 7, 11, …, 107, prime by prime. A column of ` +
    "e dots means that the order is divisible by the e-th power of p and no higher. The pattern repeats like the marks of a " +
    "ruler. Drawn from the two rules above.</figcaption></figure>"
  );
};
const vars = { orders: { html: ordersTable() }, ruler: { html: ruler() } };

/** The works an essay links to, in the order of the text: authors, title, where it appeared, and where to find it. */
const sourcesOf = (md, where) => {
  const ids = [...new Set([...md.matchAll(/\/refs\/#ref-([A-Za-z0-9_]+)/g)].map((m) => m[1]))];
  if (!ids.length) return "";
  return (
    '\n<h2 id="sources">Sources</h2><ol class="cites">' +
    ids
      .map((id) => {
        const r = refs[id];
        if (!r) throw new Error(`${where}: there is no reference ${id}`);
        const at = `${r.venue ? `, ${esc(r.venue)}` : ""}${r.volume ? ` ${esc(r.volume)}` : ""}${r.pages ? `, ${esc(r.pages)}` : ""}`;
        const links = refLinks(r);
        return (
          `<li>${esc(r.authors.join(", "))}, <a href="/refs/#ref-${esc(id)}"><em>${inline(r.title, id)}</em></a>${at}, ${r.year}.` +
          `${links ? ` ${links}` : ""}${r.proofs_unchecked ? ' <span class="legend">Recent preprint; its proofs were not checked here.</span>' : ""}</li>`
        );
      })
      .join("") +
    "</ol>"
  );
};

ESSAYS.forEach((e, i) => {
  const path = essayUrl(e);
  const md = readFileSync(join(ROOT, "web/content/essays", `${e.slug}.md`), "utf8");
  const others = ESSAYS.filter((x) => x !== e);
  page(path, {
    title: e.title,
    description: e.description,
    sided: true,
    text: true,
    ld: pageGraph({
      path,
      title: e.title,
      description: e.description,
      trail: [
        ["Notes", "/notes/"],
        [e.title, null],
      ],
    }),
    body:
      crumbsNav('<a href="/notes/">Notes</a>', esc(e.title)) +
      `\n<h1>${esc(e.title)}</h1>\n` +
      blocks(md, `essay ${e.slug}`, vars) +
      sourcesOf(md, `essay ${e.slug}`) +
      '\n<h2 id="notes">The short notes on this subject</h2><p>Written by Claude, like the notes it is drawn from. Each note has ' +
      "its sources with page or theorem, and says whether they were checked.</p><ul>" +
      e.notes.map((id) => `<li><a href="${noteUrl(id)}">${inline(NOTES_BY_ID[id].title, id)}</a></li>`).join("") +
      `</ul>\n<p>${i + 1 < ESSAYS.length ? `Next: <a href="${essayUrl(ESSAYS[i + 1])}">${esc(ESSAYS[i + 1].title)}</a>. ` : ""}` +
      `All essays: ${others.map((x) => `<a href="${essayUrl(x)}">${esc(x.title)}</a>`).join(" · ")}</p>`,
  });
});
