// Preview images (og:image, 1200×630) for the pages of the site, drawn by a browser from the built site in
// dist/: for each atlas a corner of its grid at low indices, as the site shows it in the default view; for /maps/ the
// concept map of the atlases and their maps (without its cell counts, which change with the data); for each other
// main section a card with its heading; a default card for the rest. The PNGs are committed in web/assets/og/
// (the server has no browser); web/build.mjs copies them and links each page to its image.
//
//   node web/build.mjs && node web/og.mjs            # draw them all, write web/assets/og/
//   node web/og.mjs --check                          # fail if a card would show something else (no drawing)
//
// --check compares what each card shows (the excerpt's text, the headings, the logo, this file) with
// web/assets/og/manifest.json, so a change of a low-index cell, of a heading or of the logo is noticed.

import { chromium } from "@playwright/test";
import { createHash } from "node:crypto";
import { existsSync, mkdirSync, readFileSync, readdirSync, rmSync, writeFileSync } from "node:fs";
import { dirname, extname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";

const ROOT = resolve(dirname(fileURLToPath(import.meta.url)), "..");
const DIST = join(ROOT, "dist");
const OUTDIR = join(ROOT, "web/assets/og");
const MANIFEST = join(OUTDIR, "manifest.json");
const CHECK = process.argv.includes("--check");
const W = 1200;
const H = 630;
const ROWS = 5;
const COLS = 7;
const HOST = "http://og.invalid";
// The sections with a card of their own (the main navigation without the atlases).
export const SECTIONS = [
  "maps",
  "open",
  "lean",
  "tools",
  "techniques",
  "tables",
  "notes",
  "corrections",
  "refs",
  "conventions",
  "contribute",
  "about",
  "news",
  "submissions",
  "votes",
];

const TYPES = {
  ".html": "text/html",
  ".css": "text/css",
  ".js": "text/javascript",
  ".svg": "image/svg+xml",
  ".woff2": "font/woff2",
  ".json": "application/json",
  ".png": "image/png",
};
const sha = (s) => createHash("sha256").update(s).digest("hex").slice(0, 16);

if (!existsSync(join(DIST, "index.html"))) {
  console.error("og.mjs: no dist/index.html; build the site first (node web/build.mjs)");
  process.exit(2);
}
const logo = readFileSync(join(ROOT, "web/assets/logo.svg"), "utf8");
const self = readFileSync(fileURLToPath(import.meta.url), "utf8");

if (!CHECK) mkdirSync(OUTDIR, { recursive: true });
const browser = await chromium.launch();
const ctx = await browser.newContext({
  viewport: { width: W, height: H },
  colorScheme: "light",
  reducedMotion: "reduce",
});
// dist/ through the router: no server needed, nothing leaves the machine
await ctx.route("**/*", (route) => {
  const url = new URL(route.request().url());
  if (url.origin !== HOST) return route.abort();
  let file = join(DIST, decodeURIComponent(url.pathname));
  if (url.pathname.endsWith("/")) file = join(file, "index.html");
  if (!file.startsWith(DIST) || !existsSync(file)) return route.fulfill({ status: 404, body: "" });
  return route.fulfill({
    status: 200,
    contentType: TYPES[extname(file)] || "application/octet-stream",
    body: readFileSync(file),
  });
});
const page = await ctx.newPage();

// The atlases, in the order of the site's switcher.
await page.goto(`${HOST}/`);
const atlases = await page.$$eval('nav[aria-label^="Atlases"] a.lc', (as) => [
  ...new Set(as.map((a) => new URL(a.href).pathname.split("/")[1]).filter(Boolean)),
]);

// The card: logo and name on the left, then the heading, then (for an atlas) the grid's corner.
const CARD_CSS = `
  html, body { margin: 0; width: ${W}px; height: ${H}px; overflow: hidden; background: var(--bg); }
  body > :not(#og) { display: none !important; }
  #og { box-sizing: border-box; width: ${W}px; height: ${H}px; padding: 34px 48px 30px;
        display: flex; flex-direction: column; gap: 14px; border-top: 14px solid var(--brand); font-family: inherit; color: var(--ink); }
  #og header { display: flex; align-items: center; gap: 22px; }
  #og header svg { height: 92px; width: auto; flex: none; }
  #og .site { font-size: 26px; color: var(--brand); font-weight: 700; letter-spacing: .01em; }
  #og h1 { font-size: 44px; margin: 2px 0 0; line-height: 1.15; }
  #og .desc { font-size: 26px; color: var(--muted); line-height: 1.35; margin: 0; max-width: 1080px; }
  #og .excerpt { flex: 1; display: flex; align-items: center; justify-content: center; min-height: 0; }
  #og .excerpt table.grid { transform-origin: center; }
  #og .excerpt table.grid caption { display: none; }
  #og.figure header svg { height: 64px; }
  #og.figure h1 { font-size: 40px; }
  #og .excerpt svg { width: 100%; height: 100%; min-width: 0; max-width: none; }
  #og .big { flex: 1; display: flex; align-items: center; gap: 48px; }
  #og .big svg { height: 330px; width: auto; flex: none; }
  #og footer { font-size: 22px; color: var(--muted); border-top: 1px solid var(--line); padding: 1rem;
               text-align: center; }
`;

/** Draws a card into the page, over its own content; returns the text it shows. Runs in the browser. */
function drawCard({ css, logo, title, desc, excerpt, big, figure, rows, cols }) {
  const make = (tag, cls, html = "") => {
    const e = document.createElement(tag);
    if (cls) e.className = cls;
    e.innerHTML = html;
    return e;
  };
  const number = (cell) => Number(cell.textContent.trim().replace("−", "-"));

  /** The first non-negative columns of the grid, after the one of the row numbers: their positions. */
  const columnsShown = (head, count) =>
    new Set([
      0,
      ...head
        .map((th, i) => [i, number(th)])
        .filter(([i, v]) => i > 0 && v >= 0)
        .sort((a, b) => a[1] - b[1])
        .slice(0, count)
        .map(([i]) => i),
    ]);

  /** Of the windows of consecutive rows through the one nearest index 0 (the corner experts look for): the one with the
   *  most values, then the one nearest to 0. */
  const rowsShown = (body, columns) => {
    const sorted = body
      .map((tr) => [tr, number(tr.cells[0])])
      .filter(([, v]) => !Number.isNaN(v))
      .sort((a, b) => a[1] - b[1]);
    if (!sorted.length) return new Set(body.slice(-rows)); // rows with names (the exceptional groups): the lowest
    const zero = sorted.reduce((b, r) => (Math.abs(r[1]) < Math.abs(b[1]) ? r : b), sorted[0]);
    const filled = ([tr]) =>
      [...tr.cells].filter((c, i) => columns.has(i) && i > 0 && c.querySelector(".katex")).length;
    const sum = (xs) => xs.reduce((a, b) => a + b, 0);
    let best = null;
    for (let start = 0; start + Math.min(rows, sorted.length) <= sorted.length; start++) {
      const win = sorted.slice(start, start + rows);
      if (!win.includes(zero)) continue;
      const [values, distance] = [sum(win.map(filled)), sum(win.map(([, v]) => Math.abs(v)))];
      if (!best || values > best.values || (values === best.values && distance < best.distance))
        best = { win, values, distance };
    }
    return new Set(best.win.map(([tr]) => tr));
  };

  /** The corner of the page's grid, as the explorer lays it out. */
  const gridExcerpt = () => {
    const table = document.querySelector("table#grid").cloneNode(true);
    table.removeAttribute("id");
    table.style.transform = ""; // the map's own zoom (gridmap.js) is not the card's
    const body = [...table.tBodies[0].rows];
    // a grid of one or two rows (the stable stems) shows more stems instead
    const columns = columnsShown([...table.tHead.rows[0].cells], body.length <= 2 ? 2 * cols - 2 : cols);
    const kept = rowsShown(body, columns);
    for (const tr of body) if (!kept.has(tr)) tr.remove();
    for (const tr of table.rows) [...tr.cells].forEach((c, i) => columns.has(i) || c.remove());
    table.querySelectorAll("[aria-pressed], .sel, .hl").forEach((e) => e.classList.remove("sel", "hl"));
    return table;
  };

  /** A copy of the page's figure without its counts. */
  const figureCopy = () => {
    const fig = document.querySelector(figure).cloneNode(true);
    fig.querySelectorAll(".cm-count").forEach((e) => e.remove());
    fig.querySelectorAll("[id]").forEach((e) => e.removeAttribute("id"));
    fig.removeAttribute("aria-labelledby");
    // the arrowheads point to the page's own marker, which the card hides: the clone keeps a copy
    fig.querySelectorAll("[marker-end]").forEach((e) => e.setAttribute("marker-end", "url(#og-arrow)"));
    fig.querySelector("marker")?.setAttribute("id", "og-arrow");
    return fig;
  };

  /** Scales the excerpt to its box; a wide row loses columns from the right until its formulas are large enough. */
  const fit = (table) => {
    const scale = () => {
      const box = table.parentElement.getBoundingClientRect();
      const r = table.getBoundingClientRect();
      return Math.min(box.width / r.width, box.height / r.height, 2.4);
    };
    while (scale() < 1.5 && table.tHead.rows[0].cells.length > 6)
      for (const tr of table.rows) tr.lastElementChild.remove();
    table.style.transform = `scale(${scale()})`;
  };

  const style = document.createElement("style");
  style.textContent = css;
  document.head.append(style);
  const site = '<div class="site">Atlas of Spheres</div>';
  const og = make("div", figure ? "figure" : "");
  og.id = "og";
  const h = make("h1", "", title);
  const d = make("p", "desc", desc);
  const picture = excerpt ? gridExcerpt() : figure ? figureCopy() : null;
  if (big) {
    og.innerHTML = `<div class="big">${logo}<div>${site}</div></div><footer>spheres.konradvoelkel.com</footer>`;
    og.querySelector(".big > div").append(h, d);
  } else {
    og.innerHTML = `<header>${logo}<div>${site}</div></header>`;
    og.querySelector("header > div").append(h);
    if (desc) og.append(d);
    if (picture) {
      og.append(make("div", "excerpt"));
      og.lastElementChild.append(picture);
    }
  }
  document.body.append(og);
  let shown = "";
  if (excerpt) {
    fit(picture);
    shown = picture.textContent.replace(/\s+/g, " ").trim();
  } else if (figure) shown = [...picture.querySelectorAll("text")].map((t) => t.textContent).join(" | ");
  return { shown, title: h.textContent, desc: d.textContent };
}

const card = ({ title, desc = "", excerpt = false, big = false, figure = "" }) =>
  page.evaluate(drawCard, { css: CARD_CSS, logo, title, desc, excerpt, big, figure, rows: ROWS, cols: COLS });

const jobs = [];
for (const a of atlases) jobs.push({ name: `atlas-${a}`, path: `/${a}/`, excerpt: true });
// a section whose page has a figure of its own shows it (the selector names the figure's SVG)
const FIGURES = { maps: "figure.concept-map svg" };
for (const s of SECTIONS)
  if (existsSync(join(DIST, s, "index.html")))
    jobs.push({ name: `section-${s}`, path: `/${s}/`, figure: FIGURES[s] || "" });
jobs.push({ name: "default", path: "/", big: true });

const manifest = {};
for (const job of jobs) {
  await page.goto(`${HOST}${job.path}`);
  // the explorer's data comes as a module after the page (M10): the excerpt is of the grid as app.js draws it
  if (job.excerpt) await page.waitForSelector("html[data-grid=ready]");
  await page.evaluate(() => document.fonts.ready);
  const h1 = await page.$eval("main h1", (e) => e.innerHTML);
  let title = h1;
  let desc;
  if (job.excerpt) {
    // the atlas's name as on its switcher button ("Motivic, unstable"); the page heading when it says more
    title = await page.$eval('nav[aria-label^="Atlases"] a.lc[aria-current]', (a) =>
      [...a.children]
        .map((s) => s.textContent.trim())
        .filter(Boolean)
        .join(", "),
    );
    // "S^{3,2} in Motivic, unstable": the sphere alone below the atlas's name
    desc = await page.$eval(
      "main h1",
      (e) => (/ in /.test(e.textContent) && e.querySelector(".katex")?.outerHTML) || "",
    );
  } else if (job.name === "default") {
    title = "Homotopy groups of spheres";
    desc =
      "Homotopy groups of spheres in eight homotopy theories, joined by the maps between them, each value with its " +
      "source.";
  } else if (!job.figure) desc = await page.$eval('meta[name="description"]', (m) => m.content);
  const shown = await card({ title, desc, excerpt: job.excerpt, big: !job.excerpt && !job.figure, figure: job.figure });
  manifest[job.name] = { path: job.path, inputs: sha(JSON.stringify(shown) + logo + self) };
  if (!CHECK) {
    await page.evaluate(() => document.fonts.ready);
    await page.screenshot({ path: join(OUTDIR, `${job.name}.png`), clip: { x: 0, y: 0, width: W, height: H } });
  }
}
await browser.close();

const text = JSON.stringify(manifest, null, 1) + "\n";
if (CHECK) {
  const old = existsSync(MANIFEST) ? readFileSync(MANIFEST, "utf8") : "";
  const want = JSON.parse(old || "{}");
  const stale = Object.keys({ ...want, ...manifest }).filter((k) => want[k]?.inputs !== manifest[k]?.inputs);
  if (stale.length) {
    console.error(
      `og.mjs: preview images out of date: ${stale.join(", ")}; run node web/og.mjs and commit web/assets/og/`,
    );
    process.exit(1);
  }
  console.log(`og.mjs --check: ${Object.keys(manifest).length} preview images up to date`);
} else {
  for (const f of readdirSync(OUTDIR)) if (f.endsWith(".png") && !manifest[f.slice(0, -4)]) rmSync(join(OUTDIR, f));
  writeFileSync(MANIFEST, text);
  console.log(`og.mjs: ${Object.keys(manifest).length} preview images in web/assets/og/`);
}
