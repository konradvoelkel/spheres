// The page frame: menu, subnavigation, preview image, footer; page() adds a page to the output.
import { FONT_DIR, SITE_DIR } from "./assets.mjs";
import { join } from "node:path";
import { existsSync, readdirSync, readFileSync } from "node:fs";
import { esc } from "../lib/md.mjs";
import { familyOf, sign, sprite } from "../lib/signs.mjs";
import { linkIds } from "../lib/item-ids.mjs";
import { fitTables, nameTables } from "../lib/tables.mjs";
import { BING, DATA_DIR, ORIGIN, REPO, ROOT, SITE, STAGING, WRITE } from "./config.mjs";
import { ATLAS_ORDER, atlases, B, RELEASE, VDATE, VERSION } from "./bundle.mjs";
import { idUrl } from "./links.mjs";
import { descText, markScripts, plainLabel, untilStable } from "./text.mjs";
import { pageMeta, pages, writePage } from "./output.mjs";
import { ATLAS_BUTTON } from "./console.mjs";
import { atlasCanon, atlasHead } from "./group-index.mjs";
import { pageDate } from "./dates.mjs";
import { breadcrumbs, jsonLd } from "./jsonld.mjs";
import { EXT_FILES } from "./ext.mjs";

const NAV = [
  ["/", "Atlases"],
  ["/maps/", "Maps"],
  ["/ext/", "Ext"],
  ["/open/", "Open problems"],
  ["/lean/", "Lean"],
  ["/tools/", "Tools"],
  ["/notes/", "Notes"],
  ["/corrections/", "Corrections"],
  ["/refs/", "References"],
  ...(WRITE || REPO ? [["/contribute/", "Contribute"]] : []),
  ["/about/", "About"],
];
// Pages under an entry of the menu (Konrad, 2026-12-16; SPEC §13.32): a row of buttons names them on each of them, and the
// menu marks the entry. The footer has only the version, the licences, Impressum and Privacy.
const GROUPS = [
  // Techniques under Notes (Konrad, 2026-12-23): why a group is what it is, and how such groups are computed
  [
    "Notes",
    [
      ["/notes/", "Notes"],
      ["/techniques/", "Techniques"],
    ],
  ],
  [
    "Tools",
    [
      ["/tools/", "Our tools"],
      ["/tools/others/", "Other tools"],
    ],
  ],
  [
    "References",
    [
      ["/refs/", "References"],
      ["/tables/", "Source tables"],
    ],
  ],
  [
    "About",
    [
      ["/about/", "About"],
      ["/conventions/", "Conventions"],
      ["/data/", "Data"],
      ["/progress/", "Progress"],
      ["/new-results/", "New results"],
      ["/news/", "What's new"],
    ],
  ],
  ...(WRITE
    ? [
        [
          "Contribute",
          [
            ["/contribute/", "Add information"],
            ["/submissions/", "Submissions"],
          ],
        ],
      ]
    : []),
];
// The areas with a faint drawing beside the heading (web/lib/backdrops.mjs, SPEC §13.51), on these pages only. None on / and
// /maps/, whose heads are full.
export const BACKDROPS = {
  "/ext/": "ext",
  "/open/": "open",
  "/lean/": "lean",
  "/tools/": "tools",
  "/techniques/": "techniques",
  "/notes/": "notes",
  "/corrections/": "corrections",
  "/refs/": "refs",
  "/contribute/": "contribute",
  "/about/": "about",
};
const groupOf = (path) => GROUPS.find(([, ps]) => ps.some(([p]) => p === path));

const preloadFont = (url) => `<link rel="preload" href="${url}" as="font" type="font/woff2" crossorigin>\n`;
// The site's text font in the two weights every page starts with (the others follow with the style sheet).
const TEXT_PRELOAD = ["Regular", "Bold"].map((w) => preloadFont(`${FONT_DIR}/NotoSans-${w}.woff2`)).join("");
// The two KaTeX fonts nearly every formula uses; preloaded where formulas are, so that the fallback font katex.min.css
// shows meanwhile (font-display: swap, rewritten when it is copied below) is seldom seen.
// Formulas written as plain HTML (plainmath.mjs) have the class "katex ktx"; ℤ and its kin are in KaTeX_AMS.
const KATEX_PRELOAD = (body) =>
  (/class="katex[ "]/.test(body)
    ? ["KaTeX_Main-Regular", "KaTeX_Math-Italic", ...(body.includes("mathbb") ? ["KaTeX_AMS-Regular"] : [])]
    : []
  )
    .map((f) => preloadFont(`${FONT_DIR}/katex/fonts/${f}.woff2`))
    .join("");

/**
 * title: the page's own title; " · Atlas of Spheres" is appended unless fullTitle.
 * searchTitle: what <title> says in place of it, where the page's own title ("Notes") does not name the subject.
 * noindex: utility pages (forms, lists loaded by JavaScript) stay out of search and the sitemap; "follow" says so.
 * ld: schema.org data for this page (without @context).
 * text: a sided page of prose keeps the line length of a narrow one.
 * module: a script of its own beside app.js (progress.js).
 * sided: on a wide screen the subnavigation stands beside the page and stays in view; without `sub` it lists the page's
 *   <h2>, each of which gets an id if it has none. `above`: a row that stays on top (links that are no sections).
 * stems: the sections come with the parts of the chart and some stems of the long table (the Ext pages).
 */
/**
 * The subnavigation of a long page (Konrad, 2026-12-06; SPEC §13.22): the console's look (nav.lcars) as rows of plain
 * links to the page's own sections, right below the main menu. Links only, so it works without JavaScript and with the
 * keyboard; the rows wrap on a phone. rows: [caption, [[anchor, label html, second line html?, atlas id?], …], class?].
 */
export function subnav(label, rows) {
  return (
    `<nav class="lcars subnav" aria-label="${esc(label)}">` +
    rows
      .filter(([, ls]) => ls.length)
      .map(
        ([cap, ls, cls]) =>
          `<div class="lc-row${cls ? ` ${cls}` : ""}"><span class="lc-cap" aria-hidden="true">${esc(cap)}</span><ul class="lc-btns" ` +
          `aria-label="${esc(cap)}">` +
          ls
            .map(
              ([href, text, sub, aid, current]) =>
                `<li><a class="lc${aid ? " lc-atlas" : ""}" href="${href}"${current ? ' aria-current="page"' : ""}>` +
                `${aid ? sign(aid) : ""}<span>${text}</span>${sub ? `<span>${sub}</span>` : ""}</a></li>`,
            )
            .join("") +
          "</ul></div>",
      )
      .join("\n") +
    "</nav>\n"
  );
}
/**
 * An item of a long list as one line that opens (Konrad, 2026-12-16; SPEC §13.31): its heading, with `tags` beside it, and
 * the rest on demand. The id sits on the hidden part: a link to it opens the line in every browser without JavaScript
 * (an id in the <summary> would not). title and tags hold no links: a link in a <summary> navigates instead of opening.
 * Screen readers drop a heading inside a <summary>, so download.js turns the line into a heading with a button.
 */
export const foldRow = ({ id, title, body, tags = "", h = "h3", open = false }) =>
  `<details class="row"${open ? " open" : ""}><summary><${h}>${title}</${h}>${tags ? `<span class="tags">${tags}</span>` : ""}</summary>` +
  `<div class="in" id="${esc(id)}">${body}</div></details>`;
/** "Open all": for reading through, and for searching in the page where a browser does not look into closed
 *  lines (download.js). */
export const foldAll = '<p class="fold-all" hidden><button type="button" data-fold-all>Open all</button></p>';
export const atlasButton = (aid) => (ATLAS_BUTTON[aid] || [plainLabel(atlases[aid].label), ""]).map(esc);
// Preview images (og:image), drawn by web/og.mjs from a built site and committed: an atlas's pages get its
// grid's corner, a section its card, every other page the default card.
export const OG_DIR = join(ROOT, "web/assets/og");
export const OG = new Set(
  existsSync(OG_DIR)
    ? readdirSync(OG_DIR)
        .filter((f) => f.endsWith(".png"))
        .map((f) => f.slice(0, -4))
    : [],
);
export const OG_LOGO = "The logo of the Atlas of Spheres (a figure pushing a sphere up a staircase of books)";
function ogImage(path) {
  const seg = path.split("/")[1];
  const a = atlasesByPath[seg];
  if (a && OG.has(`atlas-${seg}`))
    return [
      `atlas-${seg}`,
      `${plainLabel(a.label)}: a corner of the grid at low indices, as the Atlas of Spheres shows it`,
    ];
  if (OG.has(`section-${seg}`)) return [`section-${seg}`, `${OG_LOGO} and the heading of the section`];
  return OG.has("default") ? ["default", `${OG_LOGO} and its subtitle, “Homotopy groups of spheres”`] : null;
}
// Sections whose pages have subpages of their own (/techniques/<id>/, /tools/others/).
const SECTION_TITLES = {
  corrections: "Corrections",
  lean: "Lean",
  techniques: "Techniques",
  tools: "Tools",
};
/** The breadcrumb trail of a page that brings none: the atlas or the section it belongs to, then the page. */
export function defaultTrail(path, title) {
  const top = path.split("/")[1];
  const trail = [["Atlases", "/"]];
  if (atlasesByPath[top] && path !== `/${top}/`)
    trail.push([atlasHead(atlasesByPath[top].id), atlasCanon(atlasesByPath[top].id)]);
  else if (top && path !== `/${top}/` && SECTION_TITLES[top]) trail.push([SECTION_TITLES[top], `/${top}/`]);
  return [...trail, [plainLabel(title), null]];
}
/** Adds a page to the site: its frame around `body`, with what search engines and social networks read. */
export function page(
  path,
  {
    title,
    searchTitle = title,
    fullTitle = false,
    description,
    body,
    narrow = false,
    text = false,
    script = false,
    module = null,
    canonical = path,
    noindex = false,
    ld = null,
    sub = "",
    sided = false,
    above = "",
    stems = false,
    lastmod = null,
  },
) {
  if (pages.has(path)) throw new Error(`duplicate page ${path}`);
  const group = groupOf(path);
  const top = path.split("/")[1];
  const atlas = atlasesByPath[top]?.id;
  // sided: the page's own sections go beside it, other pages (and `above`) stay in the row on top (SPEC §13.31)
  if (sided && !sub) [body, sub] = sectionNav(title, body, stems ? stemJumps(body) : []);
  const row = sided ? above : sub;
  const side = sided ? sub.replace('class="lcars subnav"', 'class="lcars subnav side"') : "";
  const nav = markScripts((group ? groupNav(path, group, row) : row) + side);
  // style.css: main is 72rem wide, main.narrow 48rem, each with 1rem on both sides
  const content = nameTables(fitTables(markScripts(linkIds(body, idUrl, path)), narrow ? 45 : 69));
  const main = nav + content + sprite(nav + content);
  // a page below a member of a group (/techniques/<id>/) marks the group's entry too
  const head0 = (group ?? groupOf(`/${top}/`))?.[1][0][0];
  const current = head0 ?? (path === "/" || atlas ? "/" : `/${top}/`);
  const name = descText(title);
  const searched = descText(searchTitle);
  const meta = {
    // the site's name only where the title leaves room for it (search results cut titles at about 60 characters)
    title: fullTitle || searched.length > 50 ? searched : `${searched} · ${SITE}`,
    description: descText(description),
    canonical,
    noindex,
    og: ogImage(path)?.[0],
    // when the content of the page last changed (dates.mjs), never the build's date, which changes with every deploy and says
    // nothing (SEO audit 2026-12-16)
    lastmod: lastmod ?? pageDate(path),
  };
  pageMeta.set(path, meta);
  const jsonld = jsonLd(ld || breadcrumbs(defaultTrail(path, name)));
  const kind = narrow ? "narrow" : sided ? "sided" : "";
  const width = kind && ` class="${kind}${text ? " text" : ""}"`;
  const backdrop = BACKDROPS[path]
    ? `<div class="${["backdrop", BACKDROPS[path], kind].filter(Boolean).join(" ")}" aria-hidden="true"></div>\n`
    : "";
  writePage(
    path,
    `<!doctype html>\n<html lang="en">\n${head(path, name, meta, { content, jsonld, script })}` +
      // the colour of an atlas's pages (style.css: --edge)
      `<body${atlas ? ` data-theory="${familyOf(atlas)}"` : ""}>\n` +
      '<a class="skip" href="#main">Skip to content</a>\n' +
      (STAGING ? '<p class="staging">Preview: content under review. Please do not cite yet.</p>\n' : "") +
      header(current) +
      backdrop +
      `<main id="main"${width}>\n${main}\n${downloads(path, canonical)}</main>\n` +
      FOOTER +
      (script ? `<script type="module" src="${SITE_DIR}/app.js"></script>\n` : "") +
      (module ? `<script type="module" src="${SITE_DIR}/${module}"></script>\n` : "") +
      `<script type="module" src="${SITE_DIR}/download.js"></script>\n</body>\n</html>\n`,
  );
}

/** The list of the sections of a page from its <h2>: [the body, each heading with an id, the subnavigation]. */
function sectionNav(title, body, jumps) {
  const seen = new Set();
  const links = [];
  const out = body.replace(/<h2\b([^>]*)>([\s\S]*?)<\/h2>/g, (m, attrs, html) => {
    const label = html.replace(/<\/?a\b[^>]*>/g, "");
    let id = /\bid="([^"]+)"/.exec(attrs)?.[1];
    const given = Boolean(id);
    if (!given) {
      const words = untilStable(untilStable(label, /<annotation[\s\S]*?<\/annotation>/g), /<[^>]+>/g).replace(
        /&[^;]+;/g,
        "",
      );
      id = words
        .normalize("NFKD")
        .toLowerCase()
        .replace(/[^a-z0-9]+/g, "-")
        .replace(/^-|-$/g, "");
    }
    if (!id || seen.has(id)) throw new Error(`the section “${label}” of “${title}” has no id of its own: ${id}`);
    seen.add(id);
    links.push([`#${id}`, label]);
    return given ? m : `<h2${attrs} id="${id}">${html}</h2>`;
  });
  return [out, subnav("Sections of this page", [["Page", links], ...jumps])];
}

/** Places inside the long sections of an Ext page: the parts of its chart, and about ten stems of its table. */
function stemJumps(body) {
  const parts = [...body.matchAll(/<h3 id="(chart-\d+)">Stems (\d+) to (\d+)</g)].map(([, id, x, y]) => [
    `#${id}`,
    `${x}–${y}`,
  ]);
  const stems = [...body.matchAll(/id="stem-(\d+)"/g)].map((m) => Number(m[1]));
  const last = stems.at(-1);
  const some =
    last <= 160
      ? [...new Set(Array.from({ length: 17 }, (_, i) => stems.find((k) => k >= 10 * i && k < 10 * i + 10)))]
      : stems.filter((_, i) => i % Math.ceil(stems.length / 10) === 0);
  const links = some.filter((k) => k !== undefined).map((k) => [`#stem-${k}`, k.toLocaleString("en-US")]);
  return [
    ["Chart, stems", parts, "jumps"],
    ["Table, from stem", links.length > 3 ? links : [], "jumps"],
  ];
}

/** The row of the pages of a group, before the page's own subnavigation `sub` or inside it. */
function groupNav(path, [label, members], sub) {
  const nav = subnav(`Pages: ${label}`, [["Pages", members.map(([p, t]) => [p, t, "", null, p === path])]]);
  return sub ? sub.replace(/(<nav [^>]*>)/, (m) => `${m}${/<div[\s\S]*<\/div>/.exec(nav)[0]}\n`) : nav;
}

/** The modules app.js imports, directly or not: named in the head, they load at once instead of one after the other. */
function modulesOf(file, seen = new Set()) {
  const source = readFileSync(join(ROOT, "web/assets", file), "utf8");
  for (const [, imported] of source.matchAll(/^(?:import|\}) .*?"\.\/([\w-]+\.js)";$/gm))
    if (!seen.has(imported)) modulesOf(imported, seen.add(imported));
  return seen;
}
const modulePreload = (url, media) =>
  `<link rel="modulepreload" href="${esc(url)}"${media ? ` media="${media}"` : ""}>`;
const preloads = (files) => files.map((file) => modulePreload(`${SITE_DIR}/${file}`)).join("");
const PRELOAD = preloads([...modulesOf("download.js")]); // on every page
const APP_PRELOAD = preloads([...modulesOf("app.js").difference(modulesOf("download.js"))]);

function head(path, name, { title, description, canonical, noindex }, { content, jsonld, script }) {
  // noindex "follow": a page that points on to the one to index (a superseded entry)
  const robots = STAGING ? "noindex, nofollow" : noindex === "follow" ? "noindex, follow" : noindex ? "noindex" : "";
  const meta = (key, value) => `<meta name="${key}" content="${value}">`;
  const og = (key, value) => `<meta property="og:${key}" content="${value}">`;
  const image = ogImage(path);
  const [, gridData, gridNext] =
    /<table id="grid"[^>]* data-src="([^"]+)"(?: data-next="([^"]+)")?/.exec(content) ?? [];
  // the page's own JSON in the head too, so a program or agent that reads the HTML finds it without guessing
  const json = path === "/404/" ? null : dataHref(path);
  const lines = [
    "<head>",
    '<meta charset="utf-8">',
    meta("viewport", "width=device-width, initial-scale=1"),
    `<title>${esc(title)}</title>`,
    meta("description", esc(description)),
    path === "/" && BING && meta("msvalidate.01", BING),
    robots && meta("robots", robots),
    !WRITE && meta("spheres-write", "off"),
    canonical && `<link rel="canonical" href="${ORIGIN}${canonical}">`,
    json &&
      `<link rel="alternate" type="application/json" href="${json}" title="This page's raw data (JSON, CC BY 4.0)">`,
    og("site_name", SITE),
    og("type", "website"),
    og("title", esc(name)),
    og("description", esc(description)),
    canonical && og("url", `${ORIGIN}${canonical}`),
    ...(image
      ? [
          og("image", `${ORIGIN}/assets/og/${image[0]}.png`),
          og("image:width", 1200),
          og("image:height", 630),
          og("image:alt", esc(image[1])),
          meta("twitter:card", "summary_large_image"),
        ]
      : []),
    '<link rel="icon" href="/assets/favicon.svg" type="image/svg+xml">' +
      '<link rel="apple-touch-icon" href="/assets/apple-touch-icon.png">' +
      // the browser's bar in the page's own background (01-colours.css, --bg), light and dark
      '<meta name="theme-color" content="#ffffff" media="(prefers-color-scheme: light)">' +
      '<meta name="theme-color" content="#111417" media="(prefers-color-scheme: dark)">',
    `<script src="${SITE_DIR}/theme.js"></script>`,
    PRELOAD,
    script && APP_PRELOAD + (gridData ? modulePreload(`/assets/data/${gridData}`) : ""),
    // drawn at once where it is not a phone (explorer.js)
    script && gridNext && modulePreload(`/assets/data/${gridNext}`, "(min-width: 48.01rem)"),
    `${TEXT_PRELOAD}${KATEX_PRELOAD(content)}<link rel="stylesheet" href="${FONT_DIR}/katex/katex.min.css">`,
    `<link rel="stylesheet" href="${SITE_DIR}/style.css">`,
    content.includes(" data-js") && `<noscript><link rel="stylesheet" href="${SITE_DIR}/nojs.css"></noscript>`,
  ];
  return `${lines.filter(Boolean).join("\n")}\n${jsonld}</head>\n`;
}

function header(current) {
  const links = NAV.map(
    ([href, text]) => `<a href="${href}"${href === current ? ' aria-current="page"' : ""}>${text}</a>`,
  );
  return (
    '<header class="site">\n' +
    `<a class="brand" href="/"><img src="${SITE_DIR}/logo-mark.svg" alt="" width="30" height="30">${SITE}</a>\n` +
    `<nav aria-label="Main">${links.join("")}</nav>\n` +
    '<button type="button" class="theme" data-theme-switch hidden>' +
    '<svg viewBox="0 0 20 20" width="18" height="18" aria-hidden="true">' +
    '<circle cx="10" cy="10" r="8" fill="none" stroke="currentColor" stroke-width="2"/>' +
    '<path d="M10 2a8 8 0 0 1 0 16z" fill="currentColor"/></svg></button>\n' +
    '<i class="bar" aria-hidden="true"></i>\n</header>\n'
  );
}

// With a public repository (PUBLIC_REPO) the footer links to it ("Source code"), and the commit to the files as they were at
// this build, not to the diff of one change (Konrad, 2026-12-23); a build with local changes (`+dirty`) links to the
// repository, since no commit there holds what was built.
const CLEAN = VERSION.endsWith("+dirty") ? "" : VERSION;
const COMMIT = REPO
  ? `<a class="commit" href="${esc(CLEAN ? `${REPO}/tree/${CLEAN}` : REPO)}">${esc(VERSION)}</a>`
  : esc(VERSION);
const BUILD = `commit ${COMMIT}${VDATE ? ` (${esc(VDATE)})` : ""}`;
const FOOTER =
  "<footer>\n" +
  `<a class="v" href="/news/">${RELEASE ? esc(RELEASE) : "Unreleased"}</a><span class="build">${BUILD}</span>` +
  (REPO ? `<a class="source" href="${esc(REPO)}">Source code</a>` : "") +
  '<span class="lic">Licences: data, texts and pictures <a href="https://creativecommons.org/licenses/by/4.0/">CC BY 4.0</a>, ' +
  'code <a href="https://www.apache.org/licenses/LICENSE-2.0">Apache 2.0</a></span>' +
  '<a href="/impressum/">Impressum</a><a href="/privacy/">Privacy</a>\n' +
  "</footer>\n";

export const atlasesByPath = Object.fromEntries(B.atlases.map((a) => [a.path, a]));
// "Download raw data [JSON]" and "Download PDF" on every page (Konrad, 2026-12-07). The JSON: the page's own file under
// /data/ (scripts/export_pages.py); an atlas's page and / its atlas's cells file; /data/ all cells; /lean/ its targets;
// text pages have none. The PDF: the print stylesheet, through the browser's print dialog (assets/download.js), so it
// is always the page as built; on paper a line names the page, release and commit.
function dataHref(path) {
  if (path === "/") return `/data/${atlases[ATLAS_ORDER[0]].path}-cells.json`;
  if (path === "/data/") return "/data/cells.json";
  if (path === "/lean/") return "/lean/targets.json";
  if (EXT_FILES[path]) return `/data/ext/${EXT_FILES[path]}`;
  const a = atlasesByPath[path.split("/")[1]];
  if (a && path === `/${a.path}/`) return `/data/${a.path}-cells.json`;
  const rel = path.replace(/^\/|\/$/g, "") + ".json";
  return existsSync(join(DATA_DIR, rel)) ? `/data/${rel}` : null;
}
function downloads(path, canonical) {
  if (path === "/404/") return "";
  const href = dataHref(path);
  const name = `atlas-of-spheres-${href ? href.replace(/^\/(data\/)?|\.json$/g, "").replace(/\//g, "-") : ""}.json`;
  return (
    '<p class="downloads">' +
    (href
      ? `<a class="dl" href="${href}" download="${name}" type="application/json">Download raw data [JSON]</a> ` +
        (path === "/data/" ? "" : '<a class="dl" href="/data/">All data</a> ')
      : "") +
    `<button type="button" class="dl" data-print hidden title="Opens your browser's print dialog: choose “Save as ` +
    'PDF”">Download PDF</button></p>\n' +
    `<p class="print-only">${esc(SITE)}, ${ORIGIN}${canonical || path} · ` +
    (RELEASE ? `release ${esc(RELEASE)}` : "unreleased") +
    `, ${BUILD} · data, texts and pictures CC BY 4.0</p>\n`
  );
}
