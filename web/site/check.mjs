// Reads dist/ back and checks it; the build fails on any problem.
import { FONT_DIR } from "./assets.mjs";
import { existsSync, readdirSync, readFileSync, statSync } from "node:fs";
import { join, relative } from "node:path";
import { texCount, texStats } from "../lib/md.mjs";
import { rawFormulas } from "../lib/raw-formula.mjs";
import { ORIGIN, OUT, ROOT, SITE, STAGING } from "./config.mjs";
import { B } from "./bundle.mjs";
import { descText, untilStable } from "./text.mjs";
import { DATA, MAX_PAGE_BYTES, pageMeta, pages } from "./output.mjs";
import { STEM_PAGE } from "./group-index.mjs";
import { atlasDatasetId } from "./jsonld.mjs";
import { ITEM_KINDS, KIND_WORDS_OF, titleParts } from "./item-search.mjs";
import { itemUrl } from "./links.mjs";
import { atlasesByPath } from "./frame.mjs";
import { groupPageCounts } from "./pages/groups.mjs";
import { STEM_KS } from "./write.mjs";

const files = [];
const walk = (d) =>
  readdirSync(d).forEach((n) => {
    const f = join(d, n);
    statSync(f).isDirectory() ? walk(f) : files.push(f);
  });
walk(OUT);
const problems = [];
// A link to an anchor lands on an element of that id (2026-12-07: the Lean statements of the tables and the names of
// TauCeti.lean moved to pages of their own). #cell= and #sel= are read by app.js, not ids.
const idsIn = new Map();
const idsOf = (f) =>
  idsIn.get(f) ??
  // through JSON, for strings of their own: V8 keeps the whole page for each piece cut out of it
  idsIn
    .set(
      f,
      new Set(JSON.parse(JSON.stringify([...readFileSync(f, "utf8").matchAll(/\sid="([^"]+)"/g)].map((m) => m[1])))),
    )
    .get(f);
for (const f of files.filter((x) => x.endsWith(".html"))) {
  const html = readFileSync(f, "utf8");
  if (/__[A-Z_]+__|\{\{\w+\}\}/.test(html)) problems.push(`${relative(OUT, f)}: unfilled placeholder`);
  // TeX sources in KaTeX annotations and in the data-tex of plain formulas may contain "a<p" (escaped as a&lt;p): not
  // a tag shown as text
  if (
    /&lt;\/?(br|p|a|em|strong|code|div|span|ul|li)\b/.test(
      html.replace(/<annotation\b[^>]*>[\s\S]*?<\/annotation>/g, "").replace(/ data-tex="[^"]*"/g, ""),
    )
  )
    problems.push(`${relative(OUT, f)}: escaped HTML tag visible as text`);
  for (const m of html.matchAll(/(?:href|src)="(\/[^"#?]*)/g)) {
    const t = m[1];
    const ok = existsSync(join(OUT, t)) && (statSync(join(OUT, t)).isFile() || existsSync(join(OUT, t, "index.html")));
    if (!ok) problems.push(`${relative(OUT, f)}: broken link ${t}`);
  }
  for (const m of html.matchAll(/\s(?:href|src)="(?![/#?]|https?:\/\/|mailto:)([^"]*)"/g))
    problems.push(`${relative(OUT, f)}: a link that is no address: “${m[1]}”`);
  for (const m of html.matchAll(/href="(\/[^"#?]*)?(?:\?[^"#]*)?#([^"=]+)"/g)) {
    const to = m[1] ? join(OUT, m[1], m[1].endsWith("/") ? "index.html" : "") : f;
    if (to.endsWith(".html") && existsSync(to) && !idsOf(to).has(m[2].replace(/&amp;/g, "&")))
      problems.push(`${relative(OUT, f)}: link to a missing anchor ${m[1] || ""}#${m[2]}`);
  }
  if (Buffer.byteLength(html) > MAX_PAGE_BYTES)
    problems.push(
      `${relative(OUT, f)}: ${(Buffer.byteLength(html) / 1048576).toFixed(1)} MB, more than the 2 MB a page may have`,
    );
  for (const m of html.matchAll(/data-(?:src|next|cards)="([^"]*)"/g))
    if (!DATA.has(m[1])) problems.push(`${relative(OUT, f)}: data module ${m[1]} missing`);
  if (
    /<script(?! src="\/assets\/data\/site\.[0-9a-f]{12}\/theme\.js">|[^>]*(type="module" src="\/assets\/data\/site\.[0-9a-f]{12}\/(app|download|progress)\.js"|type="application\/(ld\+)?json"))/.test(
      html,
    )
  )
    problems.push(`${relative(OUT, f)}: unexpected script`);
  for (const m of html.matchAll(/<script type="application\/ld\+json">([\s\S]*?)<\/script>/g)) {
    try {
      const ld = JSON.parse(m[1]);
      if (ld["@context"] !== "https://schema.org") throw new Error("no @context");
      // every @id a page points to is defined on the page or is one of the site's fixed nodes (home page); every Dataset
      // has a licence (Google Dataset Search needs name, description and, best, licence and a source or a distribution)
      const nodes = ld["@graph"] || [ld];
      const defined = new Set(nodes.map((n) => n["@id"]).filter(Boolean));
      const site = new Set([
        `${ORIGIN}/#website`,
        `${ORIGIN}/#author`,
        `${ORIGIN}/#dataset`,
        ...B.atlases.map((a) => atlasDatasetId(a.id)),
      ]);
      const refsIn = (v) =>
        Array.isArray(v)
          ? v.flatMap(refsIn)
          : v && typeof v === "object"
            ? Object.keys(v).length === 1 && v["@id"]
              ? [v["@id"]]
              : Object.values(v).flatMap(refsIn)
            : [];
      for (const n of nodes)
        for (const id of refsIn(Object.values(n)))
          if (!defined.has(id) && !site.has(id))
            problems.push(`${relative(OUT, f)}: JSON-LD points to ${id}, defined nowhere`);
      // Google checks every Dataset, also one inside another node (357 pages had one without a description, 2026-12-16)
      const datasetsIn = (v) =>
        v && typeof v === "object"
          ? [...(v["@type"] === "Dataset" ? [v] : []), ...Object.values(v).flatMap(datasetsIn)]
          : [];
      for (const n of datasetsIn(nodes))
        if (!n.name || !(n.description?.length >= 50) || !n.creator || !n.license)
          problems.push(`${relative(OUT, f)}: Dataset ${n["@id"]} without name, description, creator or licence`);
      for (const n of nodes.filter((x) => x["@type"] === "Dataset"))
        if (!n.license || !n.description || !(n.distribution || n.isBasedOn || n.hasPart))
          problems.push(`${relative(OUT, f)}: Dataset without licence, description, or distribution/source`);
    } catch (e) {
      problems.push(`${relative(OUT, f)}: JSON-LD ${e.message}`);
    }
  }
  // a link written in Markdown that stayed text (one with a formula in it did on /news/, 2026-12-17); the page's text
  // without its tags, removed until nothing is left to remove (one pass leaves "<scr<script>ipt>" behind: CodeQL)
  const text = untilStable(untilStable(html, /<(script|style|pre|code|textarea)\b[\s\S]*?<\/\1>/g), /<[^>]+>/g);
  const raw = text.match(/(?<=(.{0,40}))\]\((?:https?:|\/|#)[^)\s]*\)/);
  if (raw) problems.push(`${relative(OUT, f)}: a link in Markdown stayed text: ${raw[1]}${raw[0]}`);
  for (const formula of rawFormulas(html)) problems.push(`${relative(OUT, f)}: a formula stayed TeX: ${formula}`);
  // in the head: a chart in the page has <title> elements of its own, the names of its points (/ext/)
  if (
    (html.split("</head>")[0].match(/<title>/g) || []).length !== 1 ||
    (html.match(/<meta name="description"/g) || []).length !== 1
  )
    problems.push(`${relative(OUT, f)}: not one title and one description`);
  if (/\son[a-z]+=/i.test(html.replace(/<script type="application\/json"[\s\S]*?<\/script>/g, "")))
    problems.push(`${relative(OUT, f)}: inline event handler`);
}
// what the drawer says of a value is HTML, its formulas typeset
for (const name of DATA) {
  const text = readFileSync(join(OUT, "assets/data", name), "utf8");
  if (name.includes("-cards."))
    for (const formula of rawFormulas(JSON.parse(text.slice("export default ".length, -2))))
      problems.push(`assets/data/${name}: a formula stayed TeX: ${formula}`);
  for (const [note] of text.matchAll(/"note":"(?:[^"\\]|\\.)*/g))
    if (note.replace(/ data-tex=\\"(?:[^"\\]|\\\\)*\\"/g, "").includes("$")) {
      problems.push(`assets/data/${name}: a note's formula stayed TeX: ${note.slice(0, 120)}`);
      break;
    }
}
// Search: every indexable page has a title of its own and a description of a useful length; canonicals point to
// pages that are their own canonical; the sitemap lists exactly the indexable pages; staging hides everything.
const seen = new Map();
const seenDesc = new Map();
const indexable = new Set();
// a title carries its item's whole statement: a shortened one can say something else (14 did, SEO audit 2026-12-16)
for (const [kind, items] of ITEM_KINDS)
  for (const it of items) {
    const title = pageMeta.get(itemUrl(it.id))?.title;
    const statement = descText(titleParts(it, KIND_WORDS_OF[kind])[0]);
    if (title && !title.includes(statement))
      problems.push(`${itemUrl(it.id)}: the title "${title}" does not carry the whole statement "${statement}"`);
  }
for (const [p, m] of pageMeta) {
  if (p === "/404/") continue;
  // Titles and descriptions say what the page answers (SEO audit 2026-12-07): a description adds to the title instead of
  // repeating it, reads as text (no TeX braces, no "1 cells"); an atlas's or item's title names homotopy groups or a
  // table, or states a value (π₆₁ˢ = 0).
  const own = m.title.replace(` · ${SITE}`, "");
  if (m.description === own || m.description.startsWith(own)) problems.push(`${p}: description repeats the title`);
  if (/[{}\\]/.test(m.description)) problems.push(`${p}: description has a brace or backslash: ${m.description}`);
  if (/[{}\\]/.test(m.title)) problems.push(`${p}: title has a brace or backslash: ${m.title}`);
  if (/[,;:]\s*:/.test(m.title)) problems.push(`${p}: title with a loose "," or ":" (cut?): ${m.title}`);
  if (descText(m.title).length > 130)
    problems.push(`${p}: title of ${descText(m.title).length} characters (search results show about 60): ${m.title}`);
  if (/\b1 (cells|values|groups|results)\b/.test(m.description)) problems.push(`${p}: description says "1 …s"`);
  const [top, kindDir] = p.split("/").slice(1);
  if (
    atlasesByPath[top] &&
    (p === `/${top}/` || ["e", "f", "r", "t", "s"].includes(kindDir)) &&
    !(/homotopy groups?\b|\btables?\b|\bstems\b/i.test(own) || /^π[^:]* = /.test(own))
  )
    problems.push(`${p}: title "${own}" names neither homotopy groups, stems nor a table, nor states a value`);
  if (m.canonical && (!pages.has(m.canonical) || pageMeta.get(m.canonical).canonical !== m.canonical))
    problems.push(`${p}: canonical ${m.canonical} is not a page that is its own canonical`);
  if (m.noindex || m.canonical !== p) continue;
  if (seen.has(m.title)) problems.push(`${p}: title "${m.title}" also on ${seen.get(m.title)}`);
  seen.set(m.title, p);
  if (seenDesc.has(m.description)) problems.push(`${p}: description also on ${seenDesc.get(m.description)}`);
  seenDesc.set(m.description, p);
  indexable.add(p);
  // search results cut a description at about 160 characters (SEO audit 2026-12-16: 42 pages longer)
  if (m.description.length < 50 || m.description.length > 160)
    problems.push(`${p}: description has ${m.description.length} characters, not 50–160`);
}
if (STEM_KS.some((k, i) => k !== STEM_KS[0] + i))
  problems.push(`llms.txt: the stem pages ${STEM_KS[0]}–${STEM_KS.at(-1)} have a gap`);
for (const k of STEM_KS) if (!pages.has(STEM_PAGE.get(k))) problems.push(`${STEM_PAGE.get(k)}: no stem page`);
const katexCss = readFileSync(join(OUT, FONT_DIR, "katex/katex.min.css"), "utf8");
if (/font-display:\s*(?!swap)/.test(katexCss) || !katexCss.includes("font-display:swap"))
  problems.push("katex.min.css: a font-display other than swap");
const sm = readFileSync(join(OUT, "sitemap.xml"), "utf8");
const smPaths = [...sm.matchAll(/<loc>([^<]*)<\/loc>/g)].map((m) => m[1].slice(ORIGIN.length));
if (smPaths.length !== indexable.size || smPaths.some((p) => !indexable.has(p)))
  problems.push(`sitemap.xml: ${smPaths.length} URLs, expected the ${indexable.size} indexable pages`);
if (
  STAGING &&
  (!readFileSync(join(OUT, "robots.txt"), "utf8").includes("Disallow: /\n") ||
    files.some(
      (f) =>
        f.endsWith(".html") && !readFileSync(f, "utf8").includes('<meta name="robots" content="noindex, nofollow">'),
    ))
)
  problems.push("staging: robots.txt or a page does not hide the site");
if (problems.length) {
  console.error(problems.slice(0, 40).join("\n"));
  throw new Error(`build: ${problems.length} problem(s)`);
}
const ts = texStats();
const big = files
  .filter((f) => f.endsWith(".html"))
  .map((f) => [statSync(f).size, relative(OUT, f)])
  .sort((x, y) => y[0] - x[0])[0];
console.log(
  `build: ${pages.size + 1} pages, ${files.length} files, ${texCount()} formulas (${ts.plain} inline as plain ` +
    `HTML, ${ts.katex} by KaTeX` +
    (ts.mismatch.length ? `, ${ts.mismatch.length} of them read differently by plainmath.mjs` : "") +
    `), ${groupPageCounts.sphere} sphere and ${groupPageCounts.stem} stem pages (${groupPageCounts.noindex} ` +
    `noindex), largest page ${big[1]} ${(big[0] / 1048576).toFixed(2)} MB, ${DATA.size} data modules, ` +
    `${STAGING ? "STAGING (noindex)" : "public"} -> ${relative(ROOT, OUT)}/`,
);
