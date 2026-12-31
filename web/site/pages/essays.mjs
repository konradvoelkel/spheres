// /notes/<slug>/: the essays, texts in web/content/essays/.
import { existsSync, readFileSync } from "node:fs";
import { join } from "node:path";
import { blocks, esc, inline, slug, tex } from "../../lib/md.mjs";
import { citeVars, numbering, workLine } from "../../lib/essay-cite.mjs";
import { closedBraid } from "../../lib/braid.mjs";
import { exponentInJ, factorsOfJ, orderOfJ } from "../../lib/image-of-j.mjs";
import { REPO, ROOT } from "../config.mjs";
import { NOTES_BY_ID, refs } from "../bundle.mjs";
import { fileDate } from "../dates.mjs";
import { ESSAYS, HISTORY, HISTORY_CHAPTERS, essayUrl, nextInGroup } from "../essays.mjs";
import { stemLink } from "../group-index.mjs";
import { crumbsNav, noteUrl, refUrl } from "../links.mjs";
import { refLinks } from "../sources.mjs";
import { pageGraph } from "../jsonld.mjs";
import { page } from "../frame.mjs";
import { PROVED } from "../lean-report.mjs";
import { WORKS } from "../works.mjs";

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
      .map(
        (n) =>
          `<tr><td>${stemLink(4 * n - 1)}</td><td>${orderOfJ(n)}</td><td>${tex(factors(n), false, "essays")}</td></tr>`,
      )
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
/** The braid of η, (σ₂⁻¹σ₁)³, closed: tests/test_braids.py computes with the same word. */
const ETA_BRAID = [-2, 1, -2, 1, -2, 1];
const etaBraid = () =>
  `<figure class="braid"><div class="tablewrap">${
    closedBraid(3, ETA_BRAID, "A braid of three strands with six crossings, its ends joined to three rings").svg
  }</div><figcaption class="legend">The braid of η, with the ends joined. Any two of the three rings can be pulled apart; ` +
  "all three together cannot. These are the Borromean rings.</figcaption></figure>";
/** A step between two states of signed points, on /notes/permutations/: the points are renamed, and a new pair appears. */
const signedPoints = () => {
  const Y = (i) => 20 + i * 24;
  const left = ["+", "+", "+", "−", "−"];
  const right = ["+", "+", "+", "+", "−", "−", "−"];
  const to = [1, 0, 2, 6, 5];
  const sign = (x, y, t) => `<text x="${x}" y="${y + 5}" text-anchor="middle">${t}</text>`;
  const s =
    left.map((t, i) => sign(20, Y(i + 1), t)).join("") +
    right.map((t, i) => sign(260, Y(i), t)).join("") +
    to.map((j, i) => `<path d="M34 ${Y(i + 1)}C120 ${Y(i + 1)} 160 ${Y(j)} 244 ${Y(j)}"/>`).join("") +
    `<path class="pair" d="M244 ${Y(3)}C196 ${Y(3)} 196 ${Y(4)} 244 ${Y(4)}"/>`;
  return (
    '<figure class="signed-points"><svg viewBox="0 0 280 184" width="280" height="184" role="img" aria-label="Three positive ' +
    "and two negative points on the left, four positive and three negative on the right. Five lines join the old points to " +
    `new places; the two new points are joined to each other">${s}</svg><figcaption class="legend">A step from three ` +
    "positive and two negative points to four and three. The old points change places, and a pair appears. The degree is 1 " +
    "on both sides. Drawn after Quillen.</figcaption></figure>"
  );
};
const vars = {
  // a proof in the repository: a link only where the repository is public
  op2proof: {
    html: REPO ? `<a href="${REPO}/blob/main/proofs/motivic-op2-cells.md">a proof</a>` : "a proof",
  },
  op2lean: {
    html: REPO
      ? `<a href="${REPO}/blob/main/lean/AtlasOfSpheres/Theory/Motivic/OctonionicPlaneCells.lean">a conditional statement</a>`
      : "a conditional statement",
  },
  signedpoints: { html: signedPoints() },
  etabraid: { html: etaBraid() },
  orders: { html: ordersTable() },
  ruler: { html: ruler() },
  // the history counts the works it is told through (web/site/works.mjs)
  works: WORKS.length,
  first: WORKS[0].year,
  last: WORKS.at(-1).year,
  gap: WORKS.filter((w) => w.year >= 1980 && w.year < 2000).length,
  proved: PROVED[0].statements.length,
};
const shortNotes = (e) =>
  '\n<h2 id="notes">The short notes on this subject</h2><p>Written by Claude, like the notes it is drawn from. Each note has ' +
  "its sources with page or theorem, and says whether they were checked.</p><ul>" +
  e.notes.map((id) => `<li><a href="${noteUrl(id)}">${inline(NOTES_BY_ID[id].title, id)}</a></li>`).join("") +
  "</ul>";

/** The works an essay cites beside the atlas's own: web/content/essays/<slug>.refs.json, if there is one. */
const extraWorks = (slug) => {
  const file = join(ROOT, "web/content/essays", `${slug}.refs.json`);
  if (!existsSync(file)) return {};
  const list = JSON.parse(readFileSync(file, "utf8"));
  for (const r of list) {
    if (refs[r.id]) throw new Error(`${slug}.refs.json: ${r.id} is a reference of the atlas already`);
    for (const f of ["id", "authors", "title", "year", "read"])
      if (!r[f] || (f === "authors" && !r.authors.length)) throw new Error(`${slug}.refs.json: ${r.id} lacks ${f}`);
  }
  return Object.fromEntries(list.map((r) => [r.id, { ...r, extra: true }]));
};
/** The list of the works an essay cites with [@Id], numbered as in the text. */
const references = (numbers, records) =>
  '\n<h2 id="references">References</h2>\n<p class="legend">A work with “record” is a source of the atlas, and its record says ' +
  "what we read of it. A work marked ∘ is cited for this text only: no value of the atlas rests on it, and the line says " +
  'what was read.</p>\n<ol class="essay-refs">' +
  [...numbers.keys()]
    .map((id) => {
      const r = records[id];
      const links = [r.extra ? "" : `<a href="${refUrl(id)}">record</a>`, refLinks(r)].filter(Boolean).join(" · ");
      return (
        `<li id="ref-${esc(id)}">${r.extra ? "∘ " : ""}${workLine(r)}${links ? ` ${links}.` : ""}` +
        `${r.extra ? ` <span class="legend">${inline(r.read, id)}</span>` : ""}</li>`
      );
    })
    .join("") +
  "</ol>";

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

const link = (e) => `<a href="${essayUrl(e)}">${esc(e.title)}</a>`;
/** The history with a line at the end of each chapter that leads to the essays on the same matter. */
const withEssays = (html) =>
  HISTORY_CHAPTERS.reduce((s, [label, es]) => {
    const at = s.indexOf(`<h2 id="${slug(label)}">`);
    if (at < 0) throw new Error(`the history has no chapter "${label}"`);
    const end = s.indexOf("<h2 ", at + 1);
    if (end < 0) throw new Error(`the history: nothing follows the chapter "${label}"`);
    return (
      `${s.slice(0, end)}<p class="chapter-essays">${es.length > 1 ? "Essays" : "Essay"} on this: ` +
      `${es.map(link).join(" · ")}</p>\n${s.slice(end)}`
    );
  }, html);
const inHistory = (e) => {
  const [label] = HISTORY_CHAPTERS.find(([, es]) => es.includes(e)) || [];
  return label
    ? `\n<p>In the <a href="${essayUrl(HISTORY)}">history</a>: <a href="${essayUrl(HISTORY)}#${slug(label)}">${esc(label)}</a>.</p>`
    : "";
};
const nextLine = (e) => {
  const next = nextInGroup(e);
  return next ? `Next in “${esc(next[0])}”: ${link(next[1])}. ` : "";
};

ESSAYS.forEach((e) => {
  const path = essayUrl(e);
  const md = readFileSync(join(ROOT, "web/content/essays", `${e.slug}.md`), "utf8");
  const records = { ...refs, ...extraWorks(e.slug) };
  const numbers = numbering(md, records, `essay ${e.slug}`);
  const cited = citeVars(md, numbers);
  const { text } = cited;
  page(path, {
    title: e.title,
    description: e.description,
    lastmod: fileDate(`web/content/essays/${e.slug}.md`, `web/content/essays/${e.slug}.refs.json`),
    sided: true,
    text: true,
    ld: pageGraph({
      path,
      title: e.title,
      description: e.description,
      ...(e.author ? { author: { "@type": "SoftwareApplication", name: e.author } } : {}),
      trail: [
        ["Notes", "/notes/"],
        [e.title, null],
      ],
    }),
    body:
      crumbsNav('<a href="/notes/">Notes</a>', esc(e.title)) +
      `\n<h1>${esc(e.title)}</h1>\n` +
      (e.author ? `<p class="byline">By ${esc(e.author)}</p>\n` : "") +
      (e === HISTORY ? withEssays : String)(blocks(text, `essay ${e.slug}`, { ...vars, ...cited.vars })) +
      (numbers.size ? references(numbers, records) : "") +
      sourcesOf(md, `essay ${e.slug}`) +
      (e.notes.length ? shortNotes(e) : "") +
      inHistory(e) +
      `\n<p>${nextLine(e)}<a href="/notes/#essays">All ${ESSAYS.length} essays</a></p>`,
  });
});
