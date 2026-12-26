import { test, expect } from "@playwright/test";
import { execFileSync } from "node:child_process";
import { existsSync, readdirSync, readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { htmlText } from "../assets/grid-core.js";

const OWN = (u, base) => new URL(u).host === new URL(base).host;

function watch(page, baseURL) {
  const foreign = [];
  const errors = [];
  page.on("request", (r) => {
    if (!OWN(r.url(), baseURL)) foreign.push(r.url());
  });
  page.on("pageerror", (e) => errors.push(String(e)));
  page.on("console", (m) => {
    if (m.type() === "error") errors.push(m.text());
  });
  return { foreign, errors };
}

test("home opens on the classical unstable atlas and lists every atlas", async ({ page, baseURL }) => {
  const w = watch(page, baseURL);
  await page.goto("/");
  await expect(page.locator("h1")).toHaveText("Homotopy groups of spheres: tables in 8 atlases");
  await expect(page.locator("nav.lcars a[data-atlas]")).toHaveCount(21);
  await expect(page.locator('nav.lcars a[aria-current="page"]')).toHaveAttribute("data-atlas", "classical_unstable");
  await expect(page.locator("#grid button.cell").first()).toBeVisible();
  await expect(page.locator(".cards.atlases .card")).toHaveCount(21);
  expect(w.foreign).toEqual([]);
  expect(w.errors).toEqual([]);
});

test("the split groups: a page for each group, its picker, a cell and the compact group it maps to", async ({
  page,
  baseURL,
}) => {
  const w = watch(page, baseURL);
  await page.goto("/motivic-sp/?base=C");
  await expect(page.locator(".sphere-pick summary")).toContainText("choose a group (4)");
  const cell = page.locator('#grid button.cell[aria-label*="a = 10, b = 6"]');
  await expect(cell).toContainText("Z/120");
  await cell.click();
  await expect(page.locator("#drawer")).toContainText("Theorem 7.5");
  await expect(page.locator('#drawer a[href^="/sp/#cell=2_10"]').first()).toBeVisible();
  await page.goto("/motivic-sp/");
  await page.locator(".sphere-pick summary").click();
  await page.locator('.sphere-pick a[href="/motivic-sp/s/inf/"]').click();
  await expect(page).toHaveURL(/\/motivic-sp\/s\/inf\//);
  await expect(page.locator("#grid button.cell").first()).toBeVisible();
  // the selector: each split group in the column of its compact form, a row above it
  const box = (id) => page.locator(`nav.lcars a[data-atlas="${id}"]`).boundingBox();
  for (const [split, compact] of [
    ["motivic_sl", "classical_su"],
    ["motivic_spin", "classical_so"],
    ["motivic_sp", "classical_sp"],
    ["motivic_exceptional", "exceptional"],
  ]) {
    const [a, b] = [await box(split), await box(compact)];
    expect(Math.abs(a.x - b.x)).toBeLessThan(1);
    expect(a.y + a.height).toBeLessThanOrEqual(b.y);
  }
  await page.goto("/motivic-exceptional/s/8/");
  await expect(page.locator("h1")).toContainText("split exceptional groups");
  expect(w.foreign).toEqual([]);
  expect(w.errors).toEqual([]);
});

test("motivic explorer: filters drive the URL, drawer opens and closes, picker keeps the view", async ({
  page,
  baseURL,
}) => {
  const w = watch(page, baseURL);
  await page.goto("/motivic-unstable/");
  await expect(page.locator("#grid button.cell").first()).toBeVisible();
  expect(await page.locator("#grid button.cell").count()).toBeGreaterThan(10);
  await expect(page.locator('nav.lcars button[data-level="sections"]')).toHaveAttribute("aria-pressed", "true"); // sections by default
  await page.locator('nav.lcars button[data-base="C"]').click();
  await expect(page).toHaveURL(/\?base=C$/);
  const z12 = page.locator('#grid button.cell[aria-label*="a = 6, b = 4"]');
  await expect(z12).toContainText("Z/12");
  await z12.click();
  await expect(page.locator("#drawer")).toBeVisible();
  await expect(page.locator("#drawer")).toContainText("Thm 7.4");
  await expect(page.locator("#drawer")).toContainText("In other atlases");
  await page.keyboard.press("Escape");
  await expect(page.locator("#drawer")).toBeHidden();
  await page.locator("details.sphere-pick > summary").click();
  await page.locator('a[data-path="/motivic-unstable/s/2-1/"]').click();
  await expect(page).toHaveURL(/\/motivic-unstable\/s\/2-1\/\?base=C$/);
  await expect(page.locator('#grid button.cell[aria-label*="a = 6, b = 4"]')).toContainText("Z/12");
  expect(w.foreign).toEqual([]);
  expect(w.errors).toEqual([]);
});

test("console: no wild-guess button, the guess is in the drawer of an open cell", async ({ page, baseURL }) => {
  const w = watch(page, baseURL);
  await page.goto("/classical-unstable/");
  const grid = page.locator("#grid");
  await expect(grid.locator("caption")).toContainText("Showing groups");
  await expect(page.locator(".atlas-heading")).toHaveText("Table of classical unstable homotopy groups of spheres");
  // Konrad, 2026-12-07: the hover-only "Wild guesses" button is gone; an open cell's drawer ends with its wild guess
  await expect(page.locator("nav.lcars [data-guess]")).toHaveCount(0);
  await expect(page.locator("nav.lcars")).not.toContainText("Wild");
  const drawer = page.locator("#drawer");
  const dt = drawer.locator("dt");
  await grid.locator('button.cell[aria-label^="i = 35, n = 2:"]').click(); // π₃₅(S²): open / unknown
  await expect(drawer).toBeVisible();
  await expect(drawer.locator("dt", { hasText: /^Status$/ }).locator("xpath=following-sibling::dd[1]")).toHaveText(
    "open / unknown",
  );
  // after "All values here" and "Known", then the link to /open/ last
  expect((await dt.allTextContents()).slice(-4)).toEqual(["All values here", "Known", "Wild guess", "Open problems"]);
  const guess = drawer.locator("dt", { hasText: /^Wild guess$/ }).locator("xpath=following-sibling::dd[1]");
  await expect(guess.locator(".open-guess .guess-val")).toContainText("Z/2");
  await expect(guess).toContainText("⚂");
  await expect(guess).toContainText("not mathematics: as if suspension (stabilization) were an isomorphism here");
  // ... and links to its own row among its atlas's open cells, /open/<atlas>/ (Konrad, 2026-12-07)
  const openLink = drawer.locator("dt", { hasText: /^Open problems$/ }).locator("xpath=following-sibling::dd[1]//a");
  await expect(openLink).toHaveAttribute("href", "/open/classical-unstable/#cell-classical_unstable-2_35");
  // a cell with a known value has none
  await drawer.locator("[data-close]").click();
  // far from the cell opened before: focus brings it into view on the map, as Tab would
  await grid.locator('button.cell[aria-label^="i = 3, n = 2:"]').focus();
  await grid.locator('button.cell[aria-label^="i = 3, n = 2:"]').click(); // π₃(S²) = ℤ
  await expect(drawer.locator("dt", { hasText: /^Value$/ })).toBeVisible();
  await expect(drawer.locator("dt", { hasText: /^Wild guess$/ })).toHaveCount(0);
  await expect(drawer.locator("dt", { hasText: /^Open problems$/ })).toHaveCount(0);
  // the row exists, once, and is the target
  await page.goto("/open/classical-unstable/#cell-classical_unstable-2_35");
  const openRow = page.locator('tr[id="cell-classical_unstable-2_35"]');
  await expect(openRow).toHaveCount(1);
  await expect(openRow).toBeInViewport();
  await expect(openRow.locator(".open-guess")).toContainText("wild guess, not mathematics:");
  // /maps/: "proved" is the literature's, and the Lean link says how far Lean is (Konrad, 2026-12-07)
  await page.goto("/maps/#rule-heller_ormsby_iso"); // the address until 2026-12-23: forwarded to its map's page (SPEC §13.50)
  await expect(page).toHaveURL(/\/maps\/c2_stable_realization\/#rule-heller_ormsby_iso$/);
  const ho = page.locator('.row:has(> [id="rule-heller_ormsby_iso"])');
  await expect(ho.locator(".badge.proved")).toHaveText("proved in the literature");
  await expect(ho).toContainText("Lean statement (proof not yet formalized)");
  // a link to a collapsed statement on /lean/ opens it; its summary is text, not a link
  await page.goto("/lean/#lean-heller_ormsby_iso"); // the address until 2026-12-23: forwarded (SPEC §13.50)
  await expect(page).toHaveURL(/\/lean\/statements\/maps\/#lean-heller_ormsby_iso$/);
  const st = page.locator("details#lean-heller_ormsby_iso");
  await expect(st).toHaveJSProperty("open", true);
  await expect(st.locator("pre")).toBeInViewport();
  await expect(st.locator("summary a")).toHaveCount(0);
  // a map rule's Lean statement: one "#", to its anchor on /lean/statements/maps/ (not /maps/#rule-…#lean)
  await page.goto("/classical-unstable/?coef=loc#cell=27_50");
  const lean = drawer.locator("dt", { hasText: /^Lean$/ }).locator("xpath=following-sibling::dd[1]//a");
  const href = await lean.getAttribute("href");
  expect(href.split("#").length).toBe(2);
  expect(href).toMatch(/^\/lean\/statements\/maps\/#lean-/);
  await page.goto(href);
  await expect(page.locator(`[id="${href.split("#")[1]}"]`)).toHaveCount(1);
  expect(w.foreign).toEqual([]);
  expect(w.errors).toEqual([]);
});

test("a cell link opens its drawer with the links to other atlases", async ({ page, baseURL }) => {
  const w = watch(page, baseURL);
  await page.goto("/classical-unstable/#cell=2_3");
  const d = page.locator("#drawer");
  await expect(d).toBeVisible();
  await expect(d).toContainText("Hatcher 2002");
  await expect(d).toContainText("Complex realization");
  await expect(d).toContainText("an isomorphism ("); // the strongest statement, then the work that proves it
  await expect(d.locator('a[title="Unstable motivic Hopf map group (pi_3_2_of_s_2_1)"]').first()).toHaveText(/\d{4}$/);
  expect(w.errors).toEqual([]);
});

test("a copied value says in words where it comes from; a map shows its strongest statement", async ({ page, baseURL }) => {
  const w = watch(page, baseURL);
  await page.goto("/motivic-stable/?base=R#cell=_.11.2");
  const d = page.locator("#drawer");
  const how = d.locator("dt", { hasText: /^How$/ }).locator("xpath=following-sibling::dd[1]");
  await expect(how).toContainText(/^Copied from .* along C₂-realization\. The map is an isomorphism there: /);
  await expect(how.locator("a").first()).toHaveAttribute("href", /^\/c2-stable\/.*#cell=_\.11\.2$/);
  await expect(d.locator("dl")).not.toContainText("c2_stable_realization"); // names, not ids
  await page.goto("/classical-unstable/#cell=3_6");
  const li = d.locator("section.links li li").filter({ has: page.locator('a[href*="/motivic-unstable/s/3-2/"][href*="6.4"]') });
  await expect(li.locator(":scope > .legend")).toContainText("an isomorphism");
  await expect(li.locator(":scope > .legend")).not.toContainText("surjective");
  await expect(li.locator("details.more-sources")).toContainText("surjective");
  // the integral isomorphisms come first in every list of links
  await page.goto("/classical-stable/#cell=_.3");
  const first = d.locator("section.links > ul.links li li > .legend").first();
  await expect(first).toContainText("an isomorphism (");
  // the drawer's rule leads to the page of its map
  const rule = await first.locator('a[href^="/maps/"]').first().getAttribute("href");
  expect(rule).toMatch(/^\/maps\/\w+\/#rule-\w+$/);
  await page.goto(rule);
  await expect(page.locator(`[id="${rule.split("#")[1]}"]`)).toHaveCount(1);
  expect(w.errors).toEqual([]);
});

test("the stable groups: the row ∞, a cell's address, the stable J and the inclusions", async ({ page, baseURL }) => {
  await page.goto(`${baseURL}/so/#cell=inf_3`);
  const drawer = page.locator("#drawer");
  await expect(drawer).toContainText("n = ∞");
  await expect(drawer.locator("section.links h3")).toHaveText(["In other atlases", "In this atlas"]);
  await expect(drawer).toContainText("surjective (Adams 1966)");
  await expect(page.locator("#grid tbody th").first()).toHaveText("∞");
  // the first link back is to the smallest size in the stable range, π₃(SO(5))
  await drawer.locator('a[href*="#cell=5_3"]').first().click();
  await expect(drawer).toContainText("n = 5");
});

test("the drawer of stem 19 explains 264, and links the note's page", async ({ page, baseURL }) => {
  const w = watch(page, baseURL);
  await page.goto("/classical-stable/#cell=_.19");
  const d = page.locator("#drawer");
  await expect(d).toBeVisible();
  await expect(d).toContainText("Why this number?");
  await expect(d).toContainText("Why Bernoulli numbers");
  // ("What it means" appears on stem 19 too since Ravenel's periodic families; stem 7 below checks that section)
  await d.locator("details.note > summary").first().click(); // notes open on demand
  await d.getByRole("link", { name: "The note on a page of its own →" }).first().click();
  await expect(page).toHaveURL(/\/notes\/\w+\/$/);
  await expect(page.locator("#sources")).toBeVisible();
  await page.goto("/classical-stable/#cell=_.7");
  await expect(d).toContainText("What it means");
  await expect(d).toContainText("Exotic spheres");
  expect(w.errors).toEqual([]);
});

test("a stem says why: its notes and essays; the essays, also on a phone", async ({ page, baseURL }) => {
  const w = watch(page, baseURL);
  await page.goto("/classical-stable/stem/3/");
  const why = page.locator("#why + ul.why");
  await expect(why.locator('a[href="/notes/k3_and_twenty_four/"]')).toBeVisible();
  await expect(why.locator('a[href="/notes/image-of-j/"]')).toBeVisible();
  await why.locator('a[href="/notes/why-24/"]').click();
  await expect(page.locator("h1")).toHaveText("Why the third stable stem is ℤ/24");
  await page.goto("/classical-stable/stem/126/");
  await expect(page.locator('ul.why a[href="/notes/kervaire_invariant_one/"]')).toBeVisible();
  await page.goto("/notes/");
  const essays = await page.locator("ul.essay-group a").evaluateAll((as) => as.map((a) => a.getAttribute("href")));
  expect(essays.length).toBe(24); // and the history, which stands above the groups
  await expect(page.locator('#essays ~ p a[href="/notes/history/"]')).toBeVisible();
  await expect(page.locator("ul.essay-paths li")).toHaveCount(3);
  essays.push("/notes/history/");
  // a chapter of the history leads to its essays, and the essay back to the chapter
  await page.goto("/notes/history/");
  await page.locator('main .chapter-essays a[href="/notes/toda-brackets/"]').click();
  await page.locator('main a[href="/notes/history/#tables"]').click();
  await expect(page.locator("h2#tables")).toBeInViewport();
  // the history links the table of all works; both fill in their counts
  await page.goto("/notes/history/");
  // its author, and a citation that leads to its line in the list of references
  await expect(page.locator("main .byline")).toHaveText("By Claude");
  await page.locator('main .cite a[href="#ref-Pontrjagin1936Oslo"]').first().click();
  await expect(page.locator("ol.essay-refs li#ref-Pontrjagin1936Oslo")).toBeInViewport();
  await expect(page.locator('ol.essay-refs li#ref-Serre1951 a[href="/refs/Serre1951/"]')).toHaveText("record");
  await page.locator('main p a[href="/notes/history/works/"]').first().click();
  await expect(page.locator("h1")).toHaveText("The works the atlas uses, by year");
  await expect(page.locator('main td a[href="/refs/Serre1951/"]')).toHaveCount(1);
  await page.setViewportSize({ width: 375, height: 812 });
  for (const path of [...essays, "/notes/history/works/", "/classical-stable/stem/3/"]) {
    await page.goto(path);
    expect([path, await page.evaluate(() => document.documentElement.scrollWidth)]).toEqual([path, 375]);
  }
  await page.goto("/notes/image-of-j/");
  await expect(page.locator(".j-ruler svg")).toBeVisible();
  // a note leads to its essay
  await page.goto("/notes/image_of_j_orders/");
  await expect(page.locator('main a[href="/notes/image-of-j/"]')).toBeVisible();
  expect(w.errors).toEqual([]);
});

test("the corrections page lists an erratum, and the drawer of a cell it is about links to it", async ({
  page,
  baseURL,
}) => {
  const w = watch(page, baseURL);
  await page.goto("/corrections/");
  await expect(page.locator("h1")).toHaveText("Corrections");
  await expect(page.locator('tr[id="aww_conjecture_5_2_10_subscript"]')).toBeVisible();
  await expect(page.locator('header.site nav a[href="/corrections/"]')).toHaveAttribute("aria-current", "page");
  await page.goto("/motivic-unstable/s/8-4/#cell=8.4_4.0"); // pi_{4,0}(S^{8,4}), AWW 5.2.10 with i = 1
  const d = page.locator("#drawer");
  await expect(d).toBeVisible();
  await expect(d.getByRole("heading", { name: "Corrections" })).toBeVisible();
  await d.locator(".erratum-line a").first().click();
  await expect(page).toHaveURL(/\/corrections\/aww_conjecture_5_2_10_subscript\/$/);
  await expect(page.locator("main")).toContainText("What the sources say");
  // the addresses until 2026-12-23: the page's name was Dissent, and an entry was an anchor on it (SPEC §13.50)
  await page.goto("/dissent/");
  await expect(page).toHaveURL(/\/corrections\/$/);
  await page.goto("/dissent/#aww_conjecture_5_2_10_subscript");
  await expect(page).toHaveURL(/\/corrections\/#aww_conjecture_5_2_10_subscript$/);
  await expect(page.locator('tr[id="aww_conjecture_5_2_10_subscript"]')).toBeInViewport();
  expect(w.errors).toEqual([]);
});

test("a cell with nothing catalogued can still be opened", async ({ page, baseURL }) => {
  const w = watch(page, baseURL);
  await page.goto("/c2-unstable/"); // the classical windows are full now
  const cell = page.getByRole("button", { name: /: nothing catalogued here/ }).first();
  await expect(cell).toBeVisible();
  await cell.click();
  const d = page.locator("#drawer");
  await expect(d).toBeVisible();
  await expect(d).toContainText("nothing catalogued in this atlas yet");
  expect(w.errors).toEqual([]);
});

test("entry pages work without JavaScript", async ({ browser }) => {
  const ctx = await browser.newContext({ javaScriptEnabled: false });
  const page = await ctx.newPage();
  await page.goto("/motivic-unstable/e/pi_3_2_of_s_2_1/");
  await expect(page.locator("h1")).toContainText("Hopf");
  await expect(page.locator(".answer .answer-value .katex")).toBeVisible();
  await expect(page.locator("ul.links").first()).toContainText("Complex realization");
  await page.goto("/classical-unstable/");
  await expect(page.locator("#grid a.cell").first()).toBeVisible();
  await expect(page.locator("#controls")).toBeHidden();
  await ctx.close();
});

// Over every page of the site (1,300), 16 at a time: one after the other runs into the time limit on a busy machine.
async function forEachPage(paths, visit) {
  const todo = [...paths];
  await Promise.all(
    Array.from({ length: 16 }, async () => {
      while (todo.length) await visit(todo.shift());
    }),
  );
}

test("every page in the sitemap is HTML with one h1", async ({ request, baseURL }) => {
  const xml = readFileSync("dist/sitemap.xml", "utf8");
  const paths = [...xml.matchAll(/<loc>[^<]*?(\/[^<]*)<\/loc>/g)].map((m) => new URL(m[1], baseURL).pathname);
  expect(paths.length).toBeGreaterThan(100);
  const wrong = [];
  await forEachPage(paths, async (p) => {
    const r = await request.get(p);
    const h1 = ((await r.text()).match(/<h1[ >]/g) || []).length;
    if (r.status() !== 200 || !r.headers()["content-type"].includes("text/html") || h1 !== 1)
      wrong.push([p, r.status(), h1]);
  });
  expect(wrong).toEqual([]);
});

test("search metadata: the dataset, breadcrumbs, canonicals and the sitemap agree", async ({ request }) => {
  const ld = (html) =>
    [...html.matchAll(/<script type="application\/ld\+json">([\s\S]*?)<\/script>/g)].map((m) => JSON.parse(m[1]));
  const canon = (html) => new URL(html.match(/<link rel="canonical" href="([^"]*)"/)[1]).pathname;
  const home = await (await request.get("/")).text();
  const ds = ld(home)[0]["@graph"].find((x) => x["@type"] === "Dataset");
  expect(ds.license).toContain("creativecommons.org/licenses/by/4.0");
  const dl = await request.get(new URL(ds.distribution[0].contentUrl).pathname);
  expect(dl.status()).toBe(200);
  expect(dl.headers()["content-type"]).toContain("json");
  const entry = await (await request.get("/motivic-unstable/e/pi_1_0_of_s_2_1/")).text();
  const crumbs = ld(entry)[0]["@graph"].find((x) => x["@type"] === "BreadcrumbList");
  expect(crumbs.itemListElement.map((x) => x.name)).toEqual([
    "Atlases",
    "Motivic unstable homotopy groups of spheres",
    "The 𝔸¹-fundamental sheaf of ℙ¹",
  ]);
  expect(await (await request.get("/c2-unstable/s/2-2/")).text()).toContain(
    "<title>Homotopy groups of S^(2σ), C₂-equivariant unstable",
  );
  // a paged atlas's landing page is its own canonical and in the sitemap (SEO audit 2026-12-07)
  for (const a of ["/motivic-unstable/", "/c2-unstable/"]) expect(canon(await (await request.get(a)).text())).toBe(a);
  const xml = readFileSync("dist/sitemap.xml", "utf8");
  expect(xml).toContain("/motivic-unstable/</loc>");
  expect(xml).toContain("/c2-unstable/</loc>");
  expect(xml).not.toContain("/contribute/</loc>");
  // a sphere page with nothing beyond the vanishing range is noindex and not in the sitemap; one with values is in it
  // (C₂ unstable has such pages, S^{nσ} for small n; the motivic ones were filled by the first-stem families)
  const spheres = ["motivic-unstable", "c2-unstable"].flatMap((a) =>
    readdirSync(`dist/${a}/s`).map((k) => [`/${a}/s/${k}/`, readFileSync(`dist/${a}/s/${k}/index.html`, "utf8")]),
  );
  const thin = spheres.filter(([, h]) => h.includes("nothing catalogued yet beyond the vanishing range"));
  expect(thin.length).toBeGreaterThan(0);
  for (const [p, h] of thin) {
    expect(h).toContain('<meta name="robots" content="noindex">');
    expect(xml).not.toContain(`${p}</loc>`);
  }
  const full = spheres.find(([, h]) => !h.includes("nothing catalogued yet"));
  expect(xml).toContain(`${full[0]}</loc>`);
});

// Group pages (SEO audit 2026-12-07, item 5): a page per classical sphere and per stable stem states each group with its
// value, status and source, without JavaScript; a stem page lists the stem's entries; thin pages stay out of search.
test("group pages: π₁₇(S¹⁰) with value and source on the page of S¹⁰, stems, the drawer's link, thin pages noindex", async ({
  page,
  request,
  baseURL,
}) => {
  const w = watch(page, baseURL);
  const canon = (html) => new URL(html.match(/<link rel="canonical" href="([^"]*)"/)[1]).pathname;
  const xml = readFileSync("dist/sitemap.xml", "utf8");
  // the sphere page: self-canonical, indexable, in the sitemap, no script but the download button's
  const html = await (await request.get("/classical-unstable/s/10/")).text();
  expect(canon(html)).toBe("/classical-unstable/s/10/");
  expect(html).not.toContain('<meta name="robots" content="noindex">');
  expect(html).not.toContain("/assets/app.js");
  expect(html).toMatch(
    /<meta name="description" content="Homotopy groups of the 10-sphere: π₁₀\(S¹⁰\) = ℤ, π₁₁\(S¹⁰\) = ℤ\/2, /,
  );
  expect(xml).toContain("/classical-unstable/s/10/</loc>");
  await page.goto("/classical-unstable/s/10/");
  await expect(page).toHaveTitle(/^π₁₀₊ₖ\(S¹⁰\): homotopy groups of the 10-sphere/);
  // the heading carries the title's statement; scripts read with their _ and ^ (hidden marks) in the page's text
  await expect(page.locator("h1")).toHaveText("π_{10+k}(S^{10}): homotopy groups of the 10-sphere");
  const row = page.locator("tr#pi-17");
  await expect(row).toContainText("π_{17}(S^{10})");
  await expect(row).toContainText("Z/240");
  await expect(row.locator(".badge.proved")).toHaveText("proved in the literature");
  await expect(row).toContainText("Toda 1962");
  await expect(row.locator('a[href="/classical-unstable/#cell=10_17"]')).toHaveCount(1);
  await expect(row.locator('a[href="/classical-stable/stem/7/"]')).toHaveCount(1); // in the stable range
  // the row's source links the full citation list below the table, with the locators of the table
  await row.locator('a[href="#src-toda_1962_unstable_tables"]').click();
  await expect(page.locator("#src-toda_1962_unstable_tables")).toContainText("Ch. XIV, Table I, p. 186");
  // a stem page for every stem (second pass: the stems with entries of their own had none), which lists those entries
  const stem = await (await request.get("/classical-stable/stem/17/")).text();
  expect(canon(stem)).toBe("/classical-stable/stem/17/");
  expect(stem).toContain("<title>π₁₇ˢ = (ℤ/2)⁴: 17th stable homotopy group of spheres (17-stem)</title>");
  // no value in the title where the group is not known integrally
  expect(await (await request.get("/classical-stable/stem/100/")).text()).toContain(
    "<title>π₁₀₀ˢ: 100th stable homotopy group of spheres (100-stem)</title>",
  );
  expect(stem).toContain('<a href="/classical-unstable/s/10/#pi-27">');
  expect(xml).toContain("/classical-stable/stem/17/</loc>");
  const llms = await (await request.get("/llms.txt")).text();
  const [, k0, k1] = llms.match(/\/classical-stable\/stem\/<k>\/ for k = (\d+) to (\d+)/);
  for (let k = +k0; k <= +k1; k++)
    expect(readdirSync(`dist/classical-stable/stem/${k}`), `stem ${k}`).toContain("index.html");
  for (const k of [51, 60, 61, 62, 70, 71, 82, 83, 84, 85, 86, 87, 90, 125, 126])
    expect(xml, `stem ${k}`).toContain(`/classical-stable/stem/${k}/</loc>`);
  await page.goto("/classical-stable/stem/61/");
  await expect(page.locator("h1")).toHaveText("π_{61}^s: the 61st stable homotopy group of spheres");
  await expect(page.locator("p.lede")).toContainText(
    /^π₆₁ˢ = 0: the 61st stable homotopy group of spheres, proved \(Wang–Xu 2017\)/,
  );
  await expect(page.locator('ul.stem-entries a[href="/classical-stable/e/classical_stable_pi_61/"]')).toHaveCount(1);
  await expect(
    page.locator('ul.stem-entries a[href="/classical-stable/e/classical_stable_pi_61_two_primary/"]'),
  ).toHaveCount(1);
  await page.goto("/classical-stable/stem/82/");
  const old82 = page.locator("ul.stem-entries li", {
    has: page.locator('a[href="/classical-stable/e/classical_stable_pi_82_iwx/"]'),
  });
  await expect(old82).toContainText("superseded by The 82nd stable homotopy group of spheres");
  await expect(page.locator("ul.stem-entries li").first()).toContainText("π₈₂ˢ = (ℤ/2)⁶ ⊕ ℤ/8 ⊕ ℤ/3 ⊕ ℤ/7");
  await page.goto("/classical-stable/stem/126/");
  await expect(page.locator("ul.stem-entries li")).toHaveCount(3);
  // prev/next go stem to stem; the atlas page links every stem's page
  await page.goto("/classical-stable/stem/59/");
  await expect(page.getByText("Neighbouring stems").locator('a[href="/classical-stable/stem/60/"]')).toHaveCount(1);
  await page.goto("/classical-stable/");
  await expect(page.locator('#by-stem ~ p a[href="/classical-stable/stem/61/"]')).toHaveText("61");
  await expect(page.locator('#by-stem ~ p a[href="/classical-stable/stem/17/"]')).toHaveText("17");
  await expect(page.locator('#by-stem ~ p a[href*="/e/"]')).toHaveCount(0);
  // nothing beyond rational information: noindex, out of the sitemap
  const thin = await (await request.get("/classical-stable/stem/127/")).text();
  expect(thin).toContain('<meta name="robots" content="noindex">');
  expect(xml).not.toContain("/classical-stable/stem/127/</loc>");
  // the explorer's drawer links the sphere's page at the group's row; the atlas page lists the spheres
  await page.goto("/classical-unstable/#cell=10_17");
  await expect(page.locator("#drawer")).toBeVisible();
  await expect(page.locator('#drawer a[href="/classical-unstable/s/10/#pi-17"]')).toBeVisible();
  await expect(page.locator('#by-sphere ~ p a[href="/classical-unstable/s/10/"]')).toHaveCount(1);
  expect(await (await request.get("/llms.txt")).text()).toContain("/classical-unstable/s/<n>/");
  expect(w.foreign).toEqual([]);
  expect(w.errors).toEqual([]);
});

// SEO audit 2026-12-07 (second pass), fix 3: a grid cell's value once in the page's text, its plain form in the link's name.
test("bounds: one statement per row, and Toda's bounds at single primes as one group (audits A2, B2)", async ({
  page,
  baseURL,
}) => {
  const w = watch(page, baseURL);
  await page.goto("/classical-unstable/s/2/");
  const row = page.locator("tr#pi-38");
  await expect(row).toContainText("unknown; nonzero (Ivanov–Mikhailov–Wu, Theorem 1); contains");
  await expect(row).toContainText(
    /contains Z\/399 = Z\/3\s*⊕\s*Z\/7\s*⊕\s*Z\/19 \(the bounds of 3 results together, see Sources\)/,
  );
  await expect(page.locator("tr#pi-42")).not.toContainText("nonzero — nonzero");
  await expect(page.locator("tr#pi-42")).not.toContainText("mod 8");
  // each prime's result is listed under Sources
  for (const p of [3, 7, 19]) await expect(page.locator(`#src-toda_1960_alpha_p${p}`)).toHaveCount(1);
  // the drawer: the combined bound under "Known", the bounds one by one, each with its source, under "All values here"
  await page.goto("/classical-unstable/#cell=2_38");
  const d = page.locator("#drawer");
  await expect(d).toBeVisible();
  const dd = (t) => d.locator("dt", { hasText: new RegExp(`^${t}$`) }).locator("xpath=following-sibling::dd[1]");
  await expect(dd("Known")).toContainText(/nonzero \(Ivanov–Mikhailov–Wu, Theorem 1\); contains Z\/399 = Z\/3\s*⊕/);
  await expect(dd("All values here").locator("li", { hasText: /^contains Z\/19 — / })).toHaveCount(1);
  // π_n(S^n) = Z on a sphere above S^8 comes from the classical degree theorem, not from Morel via a map (audit A1)
  await page.goto("/classical-unstable/s/10/");
  await expect(page.locator("tr#pi-10")).toContainText("Hopf 1931, Introduction, p. 638");
  await expect(page.locator("tr#pi-10")).not.toContainText("carried along");
  expect(w.errors).toEqual([]);
});

test("static grids: every cell names its value in aria-label and has no hidden second copy", async ({ request }) => {
  for (const p of [
    "/",
    "/classical-unstable/",
    "/classical-stable/",
    "/motivic-stable/",
    "/c2-stable/",
    "/motivic-unstable/s/2-1/",
  ]) {
    const html = await (await request.get(p)).text();
    const cells = [...html.matchAll(/<a class="cell[^"]*"[^>]*>([\s\S]*?)<\/a><\/td>/g)];
    expect(cells.length, p).toBeGreaterThan(5);
    // one assertion a page, not two a cell: Playwright records each, and 13,000 of them ran into the time limit
    const bad = cells.filter(([all, inner]) => !/aria-label="[^"]+: [^"]+; [^"]+"/.test(all) || inner.includes("sr-only"));
    expect(bad.map(([all]) => all.slice(0, 300)), p).toEqual([]);
  }
});

// SEO audit 2026-12-07 (second pass), fix 2: a superseded entry points to the newer one and stays out of search.
test('superseded entries: the newer value under the heading, "Superseded:" in title and description, noindex, follow', async ({
  request,
}) => {
  const xml = readFileSync("dist/sitemap.xml", "utf8");
  const atlas = JSON.parse(readFileSync("dist/atlas.json", "utf8"));
  const pairs = atlas.entries.filter((e) => e.supersedes).map((e) => [e.supersedes, e]);
  expect(pairs.length).toBeGreaterThanOrEqual(6);
  for (const [old, newer] of pairs) {
    const path = `/${atlas.atlases.find((a) => a.id === newer.atlas).path}/e/${old}/`;
    const html = await (await request.get(path)).text();
    const { title, description } = metaOf(html);
    expect(title, path).toMatch(/^Superseded: /);
    expect(description, path).toMatch(/^Superseded: /);
    expect(html, path).toContain('<meta name="robots" content="noindex, follow">');
    expect(html, path).toMatch(
      new RegExp(`</h1>\\n<p class="superseded" role="note"><strong>Superseded by <a href="[^"]*/e/${newer.id}/">`),
    );
    expect(xml, path).not.toContain(`${path}</loc>`);
  }
  const m82 = metaOf(await (await request.get("/classical-stable/e/classical_stable_pi_82_iwx/")).text());
  expect(m82.description).toMatch(
    /^Superseded: π₈₂ˢ = \(ℤ\/2\)⁶ ⊕ ℤ\/8 ⊕ ℤ\/3 ⊕ ℤ\/7, proved \(Burklund–Isaksen–Xu 2026/,
  );
  // not an open problem any more
  for (const path of ["/open/", "/open/groups/"])
    expect(await (await request.get(path)).text(), path).not.toContain("/e/classical_stable_pi_82_iwx/");
});

// SEO audit 2026-12-07, fixes 7–9: schema.org for the dataset and the items, dates of their own, titles and
// descriptions that say what a page answers.
const ldOf = (html) =>
  [...html.matchAll(/<script type="application\/ld\+json">([\s\S]*?)<\/script>/g)].map((m) => JSON.parse(m[1]));
const unEsc = (s) =>
  s
    .replace(/&quot;/g, '"')
    .replace(/&#39;/g, "'")
    .replace(/&lt;/g, "<")
    .replace(/&gt;/g, ">")
    .replace(/&amp;/g, "&");
const metaOf = (html) => ({
  title: unEsc(html.match(/<title>([^<]*)<\/title>/)[1]),
  description: unEsc(html.match(/<meta name="description" content="([^"]*)"/)[1]),
});

test("schema.org: the dataset with its parts and publisher, the author's ORCID, each item a Claim with its sources", async ({
  request,
}) => {
  const graph = ldOf(await (await request.get("/")).text())[0]["@graph"];
  const ds = graph.find((x) => x["@type"] === "Dataset");
  expect(ds.identifier).toMatch(/^https:\/\//);
  expect(ds.datePublished).toBe("2026-12-06");
  expect(ds.publisher["@id"]).toMatch(/#author$/);
  expect(ds.measurementTechnique.join(" ")).toMatch(/literature.*cited statement.*Lean/s);
  expect(ds.hasPart.length).toBe(21);
  for (const part of ds.hasPart) {
    expect(part["@type"]).toBe("Dataset");
    const file = await request.get(new URL(part.distribution[0].contentUrl).pathname);
    expect(file.status(), part.name).toBe(200);
    expect(new URL(part.distribution[0].contentUrl).pathname).toMatch(/^\/data\/[a-z0-9-]+-cells\.json$/);
  }
  // the ORCID iD as CITATION.cff has it, not written a second time
  const orcid = readFileSync("CITATION.cff", "utf8").match(/orcid: "([^"]+)"/)[1];
  expect(graph.find((x) => x["@type"] === "Person").sameAs).toEqual([orcid]);
  // an entry: a WebPage whose main entity is the Claim, with the works it appeared in, next to the breadcrumbs
  const html = await (await request.get("/classical-stable/e/classical_stable_pi_61/")).text();
  const [doc] = ldOf(html);
  const pg = doc["@graph"].find((x) => x["@type"] === "WebPage");
  expect(doc["@graph"].some((x) => x["@type"] === "BreadcrumbList")).toBe(true);
  // the works are nodes of the page's graph, the claim and the page point to them by @id
  const byId = (id) => doc["@graph"].find((x) => x["@id"] === id);
  const claim = pg.mainEntity;
  expect(claim["@type"]).toBe("Claim");
  expect(claim.text).toContain("Wang and Xu prove");
  const appearance = claim.appearance.map((w) => byId(w["@id"]));
  expect(appearance.map((w) => w.name)).toContain(
    "The triviality of the 61-stem in the stable homotopy groups of spheres",
  );
  for (const w of [byId(claim.firstAppearance["@id"]), ...appearance]) {
    expect(["ScholarlyArticle", "Book"]).toContain(w["@type"]);
    expect(w.author.length).toBeGreaterThan(0);
    expect(w.datePublished).toMatch(/^\d{4}$/);
  }
  expect(appearance.find((w) => w.name.startsWith("The triviality")).url).toBe("https://arxiv.org/abs/1601.02184");
  expect(appearance.some((w) => (w.identifier || "").startsWith("https://doi.org/"))).toBe(true);
  // the page: author, licence, the atlas's dataset it belongs to, the cited works
  expect(pg.author["@id"]).toMatch(/#author$/);
  expect(pg.license).toBe("https://creativecommons.org/licenses/by/4.0/");
  expect(pg.isPartOf.map((x) => x["@id"])).toContain("https://spheres.konradvoelkel.com/#dataset-classical_stable");
  expect(pg.citation.length).toBe(appearance.length);
});

test(
  "schema.org: each atlas page a Dataset with its cells file, each table a Dataset based on its sources, /refs/ " +
    "defines the works",
  async ({ request }) => {
    const atlas = ldOf(await (await request.get("/classical-stable/")).text())[0]["@graph"];
    const ds = atlas.find((x) => x["@type"] === "Dataset");
    expect(ds["@id"]).toMatch(/#dataset-classical_stable$/);
    expect(ds.license).toBe("https://creativecommons.org/licenses/by/4.0/");
    expect(ds.isPartOf["@id"]).toMatch(/#dataset$/);
    expect(ds.distribution[0].contentUrl).toMatch(/\/data\/[a-z0-9-]+-cells\.json$/);
    const doc = ldOf(await (await request.get("/classical-unstable/t/toda_unstable_table/")).text())[0]["@graph"];
    const table = doc.find((x) => x["@type"] === "Dataset");
    expect(table.license).toBe("https://creativecommons.org/licenses/by/4.0/");
    expect(table.isBasedOn.length).toBeGreaterThan(0);
    expect(doc.find((x) => x["@type"] === "WebPage").mainEntity["@id"]).toBe(table["@id"]);
    const refs = ldOf(await (await request.get("/refs/")).text())[0]["@graph"];
    expect(refs.filter((x) => ["Book", "ScholarlyArticle"].includes(x["@type"])).length).toBeGreaterThan(100);
  },
);

test(
  "titles: item titles are cut to 70 characters where a clause ends, with the searched words kept, the Lean titles " +
    "tell tables apart",
  async ({ request }) => {
    const xml = readFileSync("dist/sitemap.xml", "utf8");
    const paths = [...xml.matchAll(/<loc>([^<]*)<\/loc>/g)]
      .map((m) => new URL(m[1]).pathname)
      .filter((p) => /\/[eftr]\/[^/]+\/(lean\/)?$/.test(p));
    expect(paths.length).toBeGreaterThan(300);
    const titles = [];
    for (const p of paths) titles.push(metaOf(await (await request.get(p)).text()).title);
    expect(
      titles.filter((t) => t.includes("…")),
      "a title cut with an ellipsis",
    ).toEqual([]);
    // 165 → 167: decision 35 (b) cut one rule into three, two more rule pages whose titles carry the atlas's name
    // 167 → 168: the 91-stem has an entry, and its Lean page's title names the stem and the atlas like the others
    // 168 → 170: the 92-stem (71 characters, group and all) and the 2-primary part of the 110-stem
    // 170 → 171: the 2-primary part of the 109-stem
    expect(titles.filter((t) => t.length > 70).length, "titles over 70 characters").toBeLessThan(171);
    expect(Math.max(...titles.map((t) => t.length))).toBeLessThanOrEqual(135);
    expect(new Set(titles).size).toBe(titles.length);
    // the heading of an item page keeps the whole title, never cut
    for (const p of paths.filter((x) => !x.endsWith("/lean/")).slice(0, 80)) {
      const h1 = (await (await request.get(p)).text()).match(/<h1[^>]*>([\s\S]*?)<\/h1>/)[1];
      expect(h1, p).not.toContain("…");
    }
    const lean = metaOf(
      await (await request.get("/classical-stable/t/ravenel_five_primary_stems_91_126/lean/")).text(),
    ).title;
    expect(lean).toMatch(/^Lean 4.*table.*91 to 126/);
    // a table's Lean page says what the table states (its own text and sources), not only the generic legend; it stays indexable
    const html = await (await request.get("/classical-unstable/t/stem_33_low_spheres/lean/")).text();
    expect(html).toContain("<h2>What the table states</h2>");
    expect(html).toContain("the known unstable groups of the 33-stem");
    expect(html).toContain("/classical-unstable/t/stem_33_low_spheres/#citations");
    expect(html).not.toMatch(/<meta name="robots"/);
    const other = await (await request.get("/classical-unstable/t/oda_stems_25_31/lean/")).text();
    const intro = (h) => h.match(/<h2>What the table states<\/h2>([\s\S]*?)<dl class="facts">/)[1];
    expect(intro(other)).not.toBe(intro(html));
  },
);

test(
  "schema.org: stem, sphere and Lean pages are WebPages with author, licence, their atlas's Dataset and the " +
    "spellings; stubs name what they point to",
  async ({ request }) => {
    const graphOf = async (p) => ldOf(await (await request.get(p)).text())[0]["@graph"];
    const stem = (await graphOf("/classical-stable/stem/61/")).find((x) => x["@type"] === "WebPage");
    expect(stem.about.alternateName).toEqual(["pi_61^s", "pi^s_{61}", "61-stem"]);
    expect(stem.author).toMatchObject({ "@id": expect.stringMatching(/#author$/), name: expect.any(String) });
    expect(stem.license).toBe("https://creativecommons.org/licenses/by/4.0/");
    expect(stem.isPartOf.map((x) => x["@id"])).toContain("https://spheres.konradvoelkel.com/#dataset-classical_stable");
    const sphere = (await graphOf("/classical-unstable/s/10/")).find((x) => x["@type"] === "WebPage");
    expect(sphere.about.alternateName).toContain("pi_{10+k}(S^10)");
    const lean = (await graphOf("/classical-unstable/t/stem_33_low_spheres/lean/")).find(
      (x) => x["@type"] === "WebPage",
    );
    expect(lean.isPartOf.map((x) => x["@id"])).toContain(
      "https://spheres.konradvoelkel.com/classical-unstable/t/stem_33_low_spheres/",
    );
    // an item page's references are stubs with a name, not bare @id
    const item = (await graphOf("/classical-stable/e/classical_stable_pi_61/")).find((x) => x["@type"] === "WebPage");
    for (const ref of [item.author, ...item.isPartOf]) expect(ref.name, ref["@id"]).toBeTruthy();
    // the roadmap says what it is; llms.txt does not promise what the pages lack
    const roadmap = await (await request.get("/lean/")).text();
    expect(metaOf(roadmap).title).toMatch(/Lean 4.*homotopy groups of spheres/);
    const llms = await (await request.get("/llms.txt")).text();
    expect(llms).not.toContain("every page also links its own data");
    expect(llms).toContain("/conventions/");
    const home = await (await request.get("/")).text();
    expect(home).toContain("the stable range");
    expect(home).toContain("https://en.wikipedia.org/wiki/Homotopy_groups_of_spheres");
  },
);

test("dates: an item page's lastmod is its own newest date, shown in a <time> and given as dateModified", async ({
  request,
}) => {
  const xml = readFileSync("dist/sitemap.xml", "utf8");
  const lastmod = new Map(
    [...xml.matchAll(/<loc>([^<]*)<\/loc><lastmod>([^<]*)<\/lastmod>/g)].map((m) => [new URL(m[1]).pathname, m[2]]),
  );
  const items = [...lastmod].filter(([p]) => /\/[eftr]\/[^/]+\/$/.test(p));
  expect(items.length).toBeGreaterThan(200);
  expect(new Set(items.map(([, d]) => d)).size).toBeGreaterThan(2);
  for (const path of [
    "/classical-stable/e/classical_stable_pi_61/",
    "/classical-unstable/t/toda_1962_unstable_tables/",
    "/c2-unstable/r/c2_unstable_vanishing/",
  ]) {
    const html = await (await request.get(path)).text();
    const shown = html.match(/<dt>Last changed<\/dt><dd><time datetime="(\d{4}-\d\d-\d\d)">/)[1];
    expect(lastmod.get(path), path).toBe(shown);
    expect(ldOf(html)[0]["@graph"].find((x) => x["@type"] === "WebPage").dateModified, path).toBe(shown);
  }
  // a sphere's or a stem's page has the newest date of the items it shows, a page of text none: the build's date, which
  // stood on 283 pages, changed with every deploy (SEO audit 2026-12-16)
  const groups = [...lastmod].filter(([p]) => /\/(s|stem)\/[^/]+\/$/.test(p));
  expect(groups.length).toBeGreaterThan(200);
  expect(new Set(groups.map(([, d]) => d)).size).toBeGreaterThan(2);
  const newestItem = items
    .map(([, d]) => d)
    .sort()
    .at(-1);
  for (const [p, d] of groups) expect(d <= newestItem, `${p} ${d}`).toBe(true);
  const stem = await (await request.get("/classical-stable/stem/3/")).text();
  expect(ldOf(stem)[0]["@graph"].find((x) => x["@type"] === "WebPage").dateModified).toBe(
    lastmod.get("/classical-stable/stem/3/"),
  );
  expect(lastmod.has("/about/")).toBe(false);
});

test("titles and descriptions: the value first, the searched words, no echo of the title, no cut source", async ({
  request,
}) => {
  const m61 = metaOf(await (await request.get("/classical-stable/e/classical_stable_pi_61/")).text());
  expect(m61.title).toMatch(/^π₆₁ˢ = 0: the 61st stable homotopy group of spheres/);
  expect(m61.description).toMatch(/^Proved: π₆₁ˢ = 0\. Source: Wang–Xu 2017, Theorem 1\.9 \(v4, p\. 3\)\./);
  const atlas = metaOf(await (await request.get("/classical-unstable/")).text());
  expect(atlas.title).toMatch(/^Table of classical unstable homotopy groups of spheres/);
  expect(metaOf(await (await request.get("/classical-unstable/t/oda_stems_25_31/")).text()).title).toContain("table");
  const one = metaOf(await (await request.get("/c2-stable/f/heller_ormsby_rational_c2_zero/")).text());
  expect(one.description).toContain("the value of one cell");
  // second pass (SEO audit 2026-12-07): the searched words in the home title, no TeX braces in titles, sibling pages
  // with descriptions of their own, techniques described in whole sentences with their formulas
  expect(metaOf(await (await request.get("/")).text()).title).toBe(
    "Homotopy groups of spheres: tables in 8 atlases · Atlas of Spheres",
  );
  expect(metaOf(await (await request.get("/classical-unstable/s/17/")).text()).title).toMatch(/^π₁₇₊ₖ\(S¹⁷\): /);
  expect(metaOf(await (await request.get("/motivic-unstable/f/afw_nu_kernel/")).text()).title).toMatch(
    /^Kᴹₙ₊₂\/24 inside /,
  );
  const [zp, z] = await Promise.all(
    ["rondigs_z_p_first_stem", "rondigs_spec_z_first_stem"].map(
      async (id) => metaOf(await (await request.get(`/motivic-stable/f/${id}/`)).text()).description,
    ),
  );
  expect(zp).not.toBe(z);
  expect(zp).toContain("Spec ℤ₍ₚ₎");
  // headings carry the title's statement (the atlas's own words, "The 61-stem is trivial", were left in them)
  const h1Of = (html) => unEsc(htmlText(html.match(/<h1[^>]*>([\s\S]*?)<\/h1>/)[1]));
  expect(h1Of(await (await request.get("/classical-stable/e/classical_stable_pi_61/")).text())).toMatch(
    /^π₆₁ˢ = 0: the 61st stable homotopy group of spheres/,
  );
  for (const a of ["classical-unstable", "classical-stable", "motivic-stable", "c2-stable", "eta-periodic", "etale"]) {
    const html = await (await request.get(`/${a}/`)).text();
    expect(h1Of(html), a).toBe(metaOf(html).title.replace(/ · Atlas of Spheres$/, ""));
  }
  const hopf = metaOf(await (await request.get("/techniques/hopf_fiber_sequences/")).text()).description;
  expect(hopf).toContain("The Hopf bundle S¹→S³→S² gives πᵢ(S³)≅πᵢ(S²) for i≥3");
  for (const t of readdirSync("dist/techniques").filter((d) => !d.includes("."))) {
    const { title, description } = metaOf(readFileSync(`dist/techniques/${t}/index.html`, "utf8"));
    expect(description, t).toMatch(/[.)]$/);
    expect(`${title} ${description}`, t).not.toMatch(/[{}\\]/);
  }
  // every item page: a description of at most 160 characters that does not start with the title, has no TeX brace,
  // and ends with a whole sentence, not "…"
  const locs = [...readFileSync("dist/sitemap.xml", "utf8").matchAll(/<loc>([^<]*)<\/loc>/g)]
    .map((m) => new URL(m[1]).pathname)
    .filter((p) => /\/[eftr]\/[^/]+\/$/.test(p));
  for (const p of locs) {
    const { title, description } = metaOf(readFileSync(`dist${p}index.html`, "utf8"));
    expect(description.length, p).toBeLessThanOrEqual(160);
    expect(description.startsWith(title.replace(/ · Atlas of Spheres$/, "")), p).toBe(false);
    expect(description, p).not.toMatch(/[{}]|…$|\b1 cells\b/);
  }
});

test("preview images: every page links one, 1200×630, an atlas's pages the corner of its grid", async ({ request }) => {
  const og = (html) => new URL(html.match(/<meta property="og:image" content="([^"]*)"/)[1]).pathname;
  const locs = [...readFileSync("dist/sitemap.xml", "utf8").matchAll(/<loc>([^<]*)<\/loc>/g)].map(
    (m) => new URL(m[1]).pathname,
  );
  const seen = new Map();
  const without = [];
  await forEachPage(locs, async (path) => {
    const html = await (await request.get(path)).text();
    if (!html.includes('<meta name="twitter:card" content="summary_large_image">')) without.push(path);
    seen.set(path, og(html));
  });
  expect(without).toEqual([]);
  for (const img of new Set(seen.values())) {
    const png = await (await request.get(img)).body();
    expect(png.subarray(1, 4).toString()).toBe("PNG");
    expect([png.readUInt32BE(16), png.readUInt32BE(20)]).toEqual([1200, 630]);
  }
  expect(seen.get("/motivic-unstable/e/pi_1_0_of_s_2_1/")).toBe("/assets/og/atlas-motivic-unstable.png");
  expect(seen.get("/refs/")).toBe("/assets/og/section-refs.png");
  expect(seen.get("/")).toBe("/assets/og/default.png");
});

test("drawer: value and source, then the other atlases grouped by atlas, then statement and notes, collapsed", async ({
  page,
  baseURL,
}) => {
  const w = watch(page, baseURL);
  await page.goto("/classical-stable/#cell=_.3");
  const d = page.locator("#drawer");
  await expect(d).toBeVisible();
  await expect(d.locator(".drawer-title")).toBeVisible();
  // order of the drawer's sections
  const order = await d
    .locator("[data-body] > *")
    .evaluateAll((ns) => ns.map((n) => n.tagName + (n.className ? "." + n.className : "")));
  const at = (re) => order.findIndex((x) => re.test(x));
  expect(at(/^DL/)).toBe(0);
  expect(at(/^SECTION\.links/)).toBeGreaterThan(0);
  expect(at(/^SECTION\.links/)).toBeLessThan(at(/^H4/)); // before the statement's citations
  expect(at(/^SECTION\.links/)).toBeLessThan(at(/^DETAILS\.note/));
  // one group per atlas; links about whose map nothing is recorded are folded away
  await expect(d.locator("section.links > h4")).toHaveText([
    "Motivic, stable",
    "C₂-equivariant, stable",
    "Rotation groups",
    "Classical, unstable",
    "Classical spectra",
  ]);
  const more = d.locator("section.links > details.more").first();
  await expect(more.locator("> summary")).toContainText(/^\+\d+ more \((\d+ with )?nothing recorded about the map\)$/); // counts grow with the data; some links may have a recorded map
  await expect(more.locator("ul.links")).toBeHidden();
  await expect(d).not.toContainText("motivic_stable_pi_3_1_c"); // titles, not ids
  // notes: title and first sentence; the rest on demand
  const note = d.locator("details.note").first();
  await expect(note.locator("summary")).toContainText("the image of J");
  await expect(note).not.toHaveAttribute("open", "");
  // the drawer, everything collapsed, is far shorter than its 4,700 px before the review (measured before a note opens:
  // an open note's length is the note's, not the drawer's). 3,300 since 2026-12-05: with Gheorghe–Isaksen each motivic
  // link of this cell names two maps (about 2,200 px after the review, 3,080 px then). Stahn's rules for p = 3, 5, 7
  // (2026-12-06) share one clause with the 2-complete rule (grid-core.js mergePrimes); listed singly they made it 3,760 px.
  // 3,600 since 2026-12-06: Toda 1962 joined Hatcher as the table's original source, with its chapters (about 3,500 px).
  // 3,700 since the same day: the collapsed "Cite this cell" closes every drawer (about 50 px; 3,610 px then)
  // 4,000 since 2026-12-07: the notes on K₃(ℤ) and on tmf are about stem 3 (two folded notes, 128 px each; 3,899 px then)
  // 4,500 since 2026-12-08: the text is in the system's sans-serif, and CI's Ubuntu runner has a wider one than this
  // machine (4,241 px there, 3,930 px here); still well under the 4,700 px it guards against
  expect(await d.locator("[data-body]").evaluate((n) => n.scrollHeight)).toBeLessThan(4500);
  await note.locator("summary").click();
  await expect(note.getByRole("link", { name: "The note on a page of its own →" })).toBeVisible();
  // the value row needs no scrollbar
  const dd = d.locator("dd").nth(1);
  expect(await dd.evaluate((n) => n.scrollHeight - n.clientHeight)).toBeLessThanOrEqual(1);
  expect(await dd.evaluate((n) => getComputedStyle(n).overflowY)).toBe("hidden");
  // notes cross a proved suspension isomorphism from the stem to the unstable cell, never back
  await expect(d.locator("details.note .via")).toHaveCount(0);
  await page.goto("/classical-unstable/#cell=5_5");
  await expect(d.locator("details.note").first().locator("summary")).toContainText(/^via suspension Stem 0/);
  expect(w.errors).toEqual([]);
});

test("sphere selector: next to the heading, names every sphere, keeps the view", async ({ page, baseURL }) => {
  const w = watch(page, baseURL);
  await page.goto("/motivic-unstable/?base=C");
  const pick = page.locator(".heading-row details.sphere-pick");
  await expect(pick.locator("summary")).toContainText("S^{p,q}");
  await expect(pick.locator("summary")).toContainText("choose a sphere (91)");
  await pick.locator("summary").click();
  const panel = pick.locator(".pick-panel");
  await expect(panel).toBeVisible();
  await expect(panel.locator('a[aria-current="page"]')).toHaveAttribute(
    "aria-label",
    /^S\^\(3,2\), \d+ cells with a value(, \d+ more known in part)?(, \d+ only rationally)?(, \d+ open)?$/,
  );
  // nothing of the grid is drawn over the panel (its column numbers were, until 2026-12-23)
  const covered = await panel.locator("a").evaluateAll(
    (links) =>
      links
        .map((a) => [a, a.getBoundingClientRect()])
        .filter(([, r]) => r.top >= 0 && r.bottom <= innerHeight)
        .filter(([, r]) => document.elementFromPoint(r.x + r.width / 2, r.y + r.height / 2)?.closest(".gridwrap"))
        .length,
  );
  expect(covered).toBe(0);
  // the panel is not clipped: it fits in the window
  const box = await panel.boundingBox();
  expect(box.x + box.width).toBeLessThanOrEqual(page.viewportSize().width);
  await page.keyboard.press("Escape");
  await expect(panel).toBeHidden();
  await pick.locator("summary").click();
  await panel.getByRole("link", { name: /^S\^\(2,1\),/ }).click();
  await expect(page).toHaveURL(/\/motivic-unstable\/s\/2-1\/\?base=C$/);
  await expect(page.locator("h1.atlas-heading")).toHaveText("Homotopy groups of S^{2,1}, motivic unstable");
  // the C2 atlas names its spheres as its pages do
  await page.goto("/c2-unstable/");
  await expect(page.locator('details.sphere-pick a[aria-current="page"]')).toHaveAttribute(
    "aria-label",
    /^S\^\(1\+σ\)/,
  );
  expect(w.foreign).toEqual([]);
  expect(w.errors).toEqual([]);
});

// "Comes early": it starts on the first screen, 812 px high on the phone and 800 px on the desktop. The limit was 700 px until 2026-12-23; the fonts of
// GitHub's runner are wider, and there 706 to 744 px failed seven times with nothing wrong (research/fast-ci.md §2).
const FIRST_SCREEN = 780;

test("phone width: the console folds, the grid comes early, the drawer head stays", async ({ browser }) => {
  const ctx = await browser.newContext({ viewport: { width: 375, height: 812 } });
  const page = await ctx.newPage();
  await page.goto("/classical-unstable/");
  const lc = page.locator("nav.lcars");
  await expect(lc).toHaveAttribute("data-folded", "");
  await expect(lc.locator("[data-lc-summary]")).toHaveText("Classical unstable · spaces · groups");
  await expect(lc.locator('a[data-atlas="motivic_stable"]')).toBeHidden();
  expect((await page.locator(".gridwrap").boundingBox()).y).toBeLessThan(FIRST_SCREEN);
  expect(await page.evaluate(() => document.documentElement.scrollWidth)).toBeLessThanOrEqual(375);
  await lc.locator("[data-lc-toggle]").click();
  await expect(lc.locator('a[data-atlas="motivic_stable"]')).toBeVisible();
  // the map starts at the smallest sphere, whose row number stays in the ruler at the left
  await page.locator(".gridwrap").scrollIntoViewIfNeeded();
  await expect(page.locator(".map-rows span").filter({ hasText: /^1$/ })).toBeInViewport();
  await page.goto("/classical-stable/#cell=_.3");
  const d = page.locator("#drawer");
  await d.evaluate((n) => {
    n.scrollTop = 1000;
  });
  await expect(d.locator("[data-close]")).toBeInViewport();
  await ctx.close();
});

test("the page stays where it is when the rest of a large grid is drawn", async ({ page, baseURL }) => {
  const w = watch(page, baseURL);
  await page.goto("/classical-unstable/");
  await expect(page.locator("html")).toHaveAttribute("data-grid", "ready");
  // the top edge of the map above the window: then the browser holds on to a cell, and new rows come in above it
  await page.locator(".gridwrap.map").evaluate((n) => scrollTo(0, n.getBoundingClientRect().top + scrollY + 200));
  const top = () => page.evaluate(() => Math.round(scrollY));
  const rows = () => page.locator("#grid tbody tr").count();
  const [place, before] = [await top(), await rows()];
  await page.getByRole("button", { name: "Show the whole grid" }).evaluate((n) => n.click());
  await expect.poll(rows).toBeGreaterThan(before);
  await page.waitForTimeout(500); // the browser moves the page with its next layout
  expect(Math.abs((await top()) - place)).toBeLessThan(5);
  expect(w.errors).toEqual([]);
});

test(
  "the grid is a map: drag, zoom, whole grid, rulers; a drag opens nothing; a linked cell comes into view clear of " +
    "the drawer",
  async ({ page, baseURL }) => {
    const w = watch(page, baseURL);
    await page.goto("/classical-unstable/");
    await expect(page.locator("html")).toHaveAttribute("data-grid", "ready");
    const map = page.locator(".gridwrap.map");
    await map.scrollIntoViewIfNeeded();
    const t = () => page.locator("#grid").evaluate((n) => n.style.transform);
    // the start: zoom 1 at the bottom left (n = 1, k = -1), the rulers name rows and columns
    await expect(page.locator(".map-rows span").filter({ hasText: /^1$/ })).toBeInViewport();
    await expect(page.locator(".map-cols span").filter({ hasText: /^-1$/ })).toBeInViewport();
    expect(await t()).toContain("scale(1)");
    // a drag moves the grid and opens no cell
    const b = await map.boundingBox();
    const before = await t();
    await page.mouse.move(b.x + b.width / 2, b.y + b.height / 2);
    await page.mouse.down();
    await page.mouse.move(b.x + b.width / 2 - 250, b.y + b.height / 2 + 120, { steps: 6 });
    await page.mouse.up();
    await expect.poll(t).not.toBe(before);
    await expect(page.locator("#drawer")).toBeHidden();
    // the whole grid: zoomed out, the cells are marks
    await page.getByRole("button", { name: "Show the whole grid" }).click();
    await expect(map).toHaveClass(/\bfar\b/);
    // a key says what the marks mean; a group known at one prime only is not marked like a whole one
    await expect(page.locator(".map-key")).toContainText("only a part of the group");
    const ground = (selector) =>
      page
        .locator(selector)
        .first()
        .evaluate((n) => getComputedStyle(n).backgroundImage);
    expect(await ground("#grid .cell.partial")).toContain("gradient");
    expect(await ground('#grid .cell[data-status="proved"]:not(.partial, .gap, .lean)')).toBe("none");
    // Ctrl + wheel zooms in about the pointer
    await page.mouse.move(b.x + 200, b.y + 120);
    await page.keyboard.down("Control");
    await page.evaluate(() => {
      window.wheeled = 0;
      addEventListener("wheel", (e) => (window.wheeled += e.deltaY), { passive: true });
    });
    for (let i = 0; i < 8; i++) await page.mouse.wheel(0, -120);
    await page.keyboard.up("Control");
    // all of it has arrived (the browser may join events): a late one would stop the flight that the key 0 starts below
    await expect.poll(() => page.evaluate(() => window.wheeled)).toBe(-960);
    await expect(map).not.toHaveClass(/\bfar\b/);
    // keys on the focused map: 0 shows the whole grid, + zooms in
    await map.focus();
    await page.keyboard.press("0");
    await expect(map).toHaveClass(/\bfar\b/);
    await page.getByRole("button", { name: "Back to the start: the smallest spheres and stems" }).click();
    await expect.poll(t).toContain("scale(1)");
    // a linked cell far from the start comes into view, left of the open drawer
    await page.goto("/classical-unstable/#cell=27_50");
    await expect(page.locator("#drawer")).toBeVisible();
    const cell = await page.locator("#grid td.selected").boundingBox();
    const drawer = await page.locator("#drawer").boundingBox();
    const box = await map.boundingBox();
    // it lies wholly left of the drawer, or, wider than that room, starts right of the row numbers
    expect(cell.x).toBeGreaterThanOrEqual(box.x);
    if (cell.x + cell.width > drawer.x + 1) expect(cell.x).toBeLessThan(box.x + 80);
    expect(cell.x).toBeLessThan(drawer.x);
    await expect(page.locator(".map-rows span.selected")).toHaveText("27");
    // the map's buttons stand under it and cover no cell; the open drawer lies above them where they meet
    const tools = await page.locator(".map-tools").boundingBox();
    expect(tools.y).toBeGreaterThanOrEqual(box.y + box.height);
    await map.scrollIntoViewIfNeeded();
    const under = await page.evaluate(() => {
      const d = document.querySelector("#drawer").getBoundingClientRect();
      return [...document.querySelectorAll(".map-tools button")]
        .map((el) => {
          const r = el.getBoundingClientRect();
          const x = r.x + r.width / 2;
          const y = r.y + r.height / 2;
          if (x < d.left || y < Math.max(d.top, 0) || y > Math.min(d.bottom, innerHeight)) return null;
          return document.elementFromPoint(x, y)?.closest("#drawer") ? "drawer" : el.textContent;
        })
        .filter((v) => v !== null);
    });
    expect(under).toEqual(under.map(() => "drawer"));
    expect(w.errors).toEqual([]);
  },
);

test("coefficients: the console switches ℤ, ℚ and ∧ₚ, the URL keeps it, cells say what is computed", async ({
  page,
  baseURL,
}) => {
  const w = watch(page, baseURL);
  await page.goto("/classical-stable/");
  const lc = page.locator("nav.lcars");
  const stem3 = page.locator('#grid button.cell[aria-label^="k = 3:"]');
  await expect(lc.locator('button[data-coef="Z"]')).toHaveAttribute("aria-pressed", "true");
  await expect(lc.locator("select[data-prime]")).toBeDisabled();
  await lc.locator('button[data-coef="Q"]').click();
  await expect(page).toHaveURL(/\?coef=Q$/);
  // Serre's rational groups are in the atlas: under ⊗ℚ the cell shows a proved value (SPEC §13.20)
  await expect(stem3).toHaveAttribute("data-coef", "proved");
  await expect(stem3).toHaveAttribute("aria-label", /^k = 3: 0, proved for this localization/);
  await lc.locator('button[data-coef="comp"]').click();
  await lc.locator("select[data-prime]").selectOption("3");
  await expect(page).toHaveURL(/\?coef=comp&p=3$/);
  await expect(stem3).toHaveAttribute("data-coef", "computed");
  await expect(stem3).toHaveAttribute("aria-label", /^k = 3: .*computed by the atlas from the integral value Z\/24/);
  await expect(stem3.locator(".cv")).toHaveText("ℤ/3");
  await stem3.click();
  await expect(page.locator("#drawer")).toContainText("Computed by the atlas");
  // a value that is not finitely generated: the integral value, nothing computed
  await page.goto("/motivic-stable/?coef=Q");
  await expect(page.locator('#grid button.cell[data-coef="none"]').first()).toHaveAttribute(
    "aria-label",
    /nothing computed/,
  );
  expect(w.errors).toEqual([]);
});

// ---------- write path (SPEC §14); local dev server only ----------
const LIVE = !!process.env.SMOKE_BASE_URL;
// The marks "proved in Lean" come from the axiom audit (build/lean-audit.json, written by the Lean build; the build copies
// it into dist/). CI's site job has no Lean build, so its tree has no audit and the tests of those marks skip there;
// check.sh and the live site have it.
const NO_AUDIT = !LIVE && !existsSync("dist/lean-audit.json");
const NO_AUDIT_WHY = "no Lean audit in this build (build/lean-audit.json comes from the Lean build)";

test("corrections: an open entry has a button to the form, prefilled with the entry and its cell; a settled one a link to object", async ({
  page,
  request,
  baseURL,
}) => {
  const w = watch(page, baseURL);
  await page.goto("/corrections/");
  // the table by paper: four cells a line, who says so, and a link to the argument
  const lines = page.locator(".corr-papers tbody tr");
  expect(await lines.count()).toBeGreaterThan(50);
  await expect(lines.locator("> td")).toHaveCount(4 * (await lines.count()));
  await expect(lines.locator(".badge")).toHaveCount(await lines.count());
  // the atlas's own corrections come first
  await expect(page.locator("main h2").first()).toHaveText("Corrections to the atlas");
  // no TeX left raw, in the locators of the sources either
  expect(await page.locator("main").evaluate((m) => m.innerText.includes("$"))).toBe(false);
  // every entry's page: an open one has the button (none is open since 2026-12-22, and the page says so), a settled one the link
  const { errata } = await (await request.get("/atlas.json")).json();
  const open = errata.filter((e) => e.resolution.state === "open").length;
  if (!open) await expect(page.locator("main")).toContainText("No entry is open at the moment.");
  for (const e of errata) {
    const html = await (await request.get(`/corrections/${e.id}/`)).text();
    expect(html, e.id).toContain(e.resolution.state === "open" ? "Resolve this" : "Is this wrong? Tell us");
  }
  // the address such a button has, for one entry
  await page.goto(
    "/contribute/?atlas=motivic_unstable&target=p%3D3%2Cq%3D2&source=a%3D6%2Cb%3D3&item=abh_survey_bijectivity_claim",
  );
  await expect(page).toHaveURL(/\/contribute\/\?/);
  await expect(page.locator("#f-atlas")).toHaveValue("motivic_unstable");
  await expect(page.locator("#f-target")).toHaveValue("p=3,q=2");
  await expect(page.locator("#f-source")).toHaveValue("a=6,b=3");
  await expect(page.locator("#f-item")).toHaveValue("abh_survey_bijectivity_claim");
  await expect(page.locator("#started-from")).toContainText("correction");
  await expect(page.locator("#started-from")).toContainText("Say what settles it");
  await expect(page.locator("#f-description")).toHaveValue(/^About the correction “/);
  expect(w.errors).toEqual([]);
});

test("add information: prefilled from a cell, submitted, listed without its description", async ({ page, baseURL }) => {
  test.skip(LIVE, "never submit to a live site");
  const w = watch(page, baseURL);
  await page.goto("/motivic-unstable/?base=C&level=sections");
  await page.locator('#grid button.cell[aria-label*="a = 6, b = 4"]').click();
  await page.locator("#drawer a", { hasText: "Add information" }).click();
  await expect(page).toHaveURL(/\/contribute\/\?/);
  await expect(page.locator("#f-atlas")).toHaveValue("motivic_unstable");
  await expect(page.locator("#f-base")).toHaveValue("C");
  await expect(page.locator("#f-source")).toHaveValue("a=6,b=4");
  await expect(page.locator("#started-from")).toBeVisible();
  await page.selectOption("#f-atlas", "classical_unstable"); // the reader may switch atlas
  await expect(page.locator("#keys-hint")).toContainText("indices n");
  await page.fill("#f-reference", "Toda, Composition methods, 1962");
  await page.fill("#f-description", "e2e: the classical group, for comparison");
  await page.check('input[name="consent"]');
  await page.click('button[type="submit"]');
  await expect(page.locator("h1")).toHaveText("Thank you");
  await page.goto("/submissions/");
  const sub = page.locator("ol.submissions > li").first();
  await expect(sub).toContainText("Toda, Composition methods");
  await expect(sub).toContainText("pending");
  await expect(sub).not.toContainText("e2e: the classical group");
  expect(w.foreign).toEqual([]);
  expect(w.errors).toEqual([]);
});

test("report a mistake: from a result's page and from a cell, without a reference, listed; the votes are gone", async ({
  page,
  baseURL,
}) => {
  test.skip(LIVE, "never submit to a live site");
  const w = watch(page, baseURL);
  await page.goto("/motivic-unstable/?base=C&level=sections");
  await page.locator('#grid button.cell[aria-label*="a = 6, b = 4"]').click();
  await expect(page.locator("#drawer .actions a")).toHaveText(["Add information", "Report a mistake"]);
  await page.locator("#drawer a", { hasText: "Report a mistake" }).click();
  await expect(page.locator("h1")).toHaveText("Report a mistake");
  await expect(page.locator("#f-source")).toHaveValue("a=6,b=4");
  // what the votes had stored goes on the next visit; nothing else is kept in the browser (privacy page)
  await page.evaluate(() => localStorage.setItem("spheres-votes", "{}"));
  await page.goto("/motivic-unstable/e/pi_1_0_of_s_2_1/");
  expect(await page.evaluate(() => [localStorage.length, sessionStorage.length, document.cookie])).toEqual([0, 0, ""]);
  await expect(page.locator("main button", { hasText: /confirm|doubt/ })).toHaveCount(0);
  await page.locator(".actions a", { hasText: "Report a mistake" }).click();
  await expect(page.locator("h1")).toHaveText("Report a mistake");
  await expect(page).toHaveTitle(/^Report a mistake/);
  await expect(page.locator("#f-item")).toHaveValue("pi_1_0_of_s_2_1");
  await page.fill("#f-description", "e2e: the base is wrong");
  await page.check('input[name="consent"]');
  await page.click('button[type="submit"]'); // no reference
  await expect(page.locator("h1")).toHaveText("Thank you");
  await page.goto("/submissions/");
  const sub = page.locator("ol.submissions > li").first();
  await expect(sub).toContainText("a mistake in the atlas");
  await expect(sub).not.toContainText("e2e: the base is wrong");
  await page.goto("/mod/");
  await expect(page.locator("table.modlist").first()).toContainText("Mistake");
  // the form itself still asks for a reference, and offers the other way
  await page.goto("/contribute/");
  await expect(page.locator("#f-reference")).toHaveJSProperty("required", true);
  await page.goto("/votes/doubts/"); // the old address
  await expect(page).toHaveURL(/\/contribute\/\?about=mistake$/);
  await expect(page.locator("#f-reference")).toHaveJSProperty("required", false);
  expect(w.foreign).toEqual([]);
  expect(w.errors).toEqual([]);
});

test("a selected cell stays framed, and the console opens the corresponding cell in another atlas", async ({
  page,
  baseURL,
}) => {
  const w = watch(page, baseURL);
  await page.goto("/motivic-unstable/?base=C");
  await page.locator('#grid button.cell[aria-label*="a = 6, b = 4"]').click();
  await expect(page).toHaveURL(/\?base=C#cell=3\.2_6\.4$/);
  await page.keyboard.press("Escape"); // closing the drawer keeps the selection
  await expect(page.locator("#drawer")).toBeHidden();
  await expect(page).toHaveURL(/#sel=3\.2_6\.4$/);
  await expect(page.locator("#grid td.selected")).toHaveCount(1);
  await expect(page.locator("#grid td.selected button")).toContainText("Z/12");
  await expect(page.locator("#grid td.selected button")).toBeFocused();
  // complex realization: pi_{6,4}(S^{3,2}) over C -> pi_6(S^3), opened on click
  const cu = page.locator('nav.lcars a[data-atlas="classical_unstable"]');
  await expect(cu).toHaveAttribute("href", "/classical-unstable/#sel=3_6&from=motivic_unstable:3.2_6.4");
  await cu.click();
  await expect(page.locator("#grid td.selected button")).toHaveAttribute("aria-label", /n = 3: Z\/12/);
  await expect(page.locator("#drawer")).toBeHidden();
  // and back: the cell it came from, over the base the map starts from
  await page.locator('nav.lcars a[data-atlas="motivic_unstable"]').click();
  await expect(page).toHaveURL(/\/motivic-unstable\/s\/3-2\/\?base=C#sel=3\.2_6\.4/);
  await expect(page.locator("#grid td.selected button")).toContainText("Z/12");
  // an open drawer travels along; a stable stem goes to the first sphere of the stable range (Freudenthal)
  await page.goto("/classical-stable/#cell=_.3");
  await expect(page.locator("#drawer")).toBeVisible();
  await page.locator('nav.lcars a[data-atlas="classical_unstable"]').click();
  await expect(page).toHaveURL(/\/classical-unstable\/#cell=5_8&from=classical_stable:_\.3$/);
  await expect(page.locator("#drawer")).toBeVisible();
  await expect(page.locator("#grid td.selected button")).toHaveAttribute("aria-label", /n = 5: Z\/24/);
  // Escape twice: drawer, then selection
  await page.keyboard.press("Escape");
  await page.keyboard.press("Escape");
  await expect(page.locator("#grid td.selected")).toHaveCount(0);
  await expect(page).toHaveURL(/\/classical-unstable\/$/);
  await expect(page.locator('nav.lcars a[data-atlas="classical_stable"]')).toHaveAttribute(
    "href",
    "/classical-stable/",
  );
  expect(await page.evaluate(() => localStorage.length + sessionStorage.length)).toBe(0); // the URL holds it all
  expect(w.foreign).toEqual([]);
  expect(w.errors).toEqual([]);
});

test("links to other atlases keep the base, and a cell's link can be copied", async ({ page, context, baseURL }) => {
  const w = watch(page, baseURL);
  // a map into this atlas, evaluated over C in the other: pi^s_3 -> pi_{3,1}(1) over C, where it is Z/24 (ℂ is the
  // motivic stable atlas's default base since 2026-12-07: no query)
  await page.goto("/classical-stable/#cell=_.3");
  const toMot = page.locator("#drawer ul.links a[href^='/motivic-stable/#cell=_.3.1&']").first(); // not the first link: weight 0 (Levine) may come first
  await expect(toMot).toHaveCount(1);
  await toMot.click();
  await expect(page.locator("#drawer")).toContainText("Z/24");
  await expect(page.locator('nav.lcars button[data-base="C"]')).toHaveAttribute("aria-pressed", "true");
  // real realization is defined over R only
  await page.goto("/classical-unstable/#cell=2_3");
  await expect(page.locator("#drawer ul.links a[href^='/motivic-unstable/'][href*='#cell=5.3_3.0']")).toHaveAttribute(
    "href",
    /\?base=R#/,
  );
  // a map out of this atlas that keeps the base: stabilization over C opens the stable atlas over C
  await page.goto("/motivic-unstable/s/3-2/?base=C#sel=3.2_2.2");
  await expect(page.locator('nav.lcars a[data-atlas="motivic_stable"]')).toHaveAttribute(
    "href",
    /^\/motivic-stable\/#sel=/,
  );
  // ... and over a perfect field k, which is no longer that atlas's default, the base goes along
  await page.goto("/motivic-unstable/s/3-2/#sel=3.2_2.2");
  await expect(page.locator('nav.lcars a[data-atlas="motivic_stable"]')).toHaveAttribute(
    "href",
    /^\/motivic-stable\/\?base=perfect_field#sel=/,
  );
  // clicking a cell writes its address; Copy link copies it without the round-trip note
  await context.grantPermissions(["clipboard-read", "clipboard-write"]);
  await page.goto("/motivic-unstable/?base=C");
  await page.locator('#grid button.cell[aria-label*="a = 6, b = 4"]').click();
  await expect(page).toHaveURL(/\/motivic-unstable\/\?base=C#cell=3\.2_6\.4$/);
  await page.locator("#drawer [data-copy-link]").click();
  await expect(page.locator("#drawer [data-copy-link] + .copy-note[role=status]")).toHaveText("Link copied");
  await expect(page.locator("#drawer [data-copy-link]")).toHaveText("Copy link");
  expect(await page.evaluate(() => navigator.clipboard.readText())).toBe(
    `${baseURL}/motivic-unstable/?base=C#cell=3.2_6.4`,
  );
  expect(w.errors).toEqual([]);
});

test("references: newest first, alphabetical or most cited, kept in the address", async ({ page, baseURL }) => {
  const w = watch(page, baseURL);
  const col = (attr) => page.locator("#reflist > li").evaluateAll((lis, a) => lis.map((li) => li.dataset[a]), attr);
  await page.goto("/refs/");
  await expect(page.locator("#ref-sort")).toBeVisible();
  const years = (await col("year")).map(Number);
  expect(years).toEqual([...years].sort((a, b) => b - a));
  await page.getByRole("button", { name: "alphabetical" }).click();
  await expect(page).toHaveURL(/\/refs\/\?sort=alpha$/);
  const names = await col("alpha");
  expect(names).toEqual([...names].sort((a, b) => a.localeCompare(b)));
  await page.getByRole("button", { name: "most cited" }).click();
  await expect(page.getByRole("button", { name: "most cited" })).toHaveAttribute("aria-pressed", "true");
  const uses = (await col("uses")).map(Number);
  expect(uses).toEqual([...uses].sort((a, b) => b - a));
  await page.reload();
  expect((await col("uses")).map(Number)).toEqual(uses); // the order survives a reload
  await page.getByRole("button", { name: "newest first" }).click();
  await expect(page).toHaveURL(/\/refs\/$/);
  // works nobody here has a copy of: the call for help stands above the list, poster first, and a badge in the list
  // leads back to it; a link to #not-seen shows the poster whole
  await expect(page.locator("#not-seen > .wanted")).toContainText("Wanted");
  await expect(page.locator("#not-seen h2")).toHaveText(
    `Sources not yet seen (${await page.locator("ol.unseen > li").count()})`,
  );
  expect(
    await page.evaluate(() => {
      const a = document.getElementById("not-seen"),
        b = document.getElementById("reflist");
      return !!(a.compareDocumentPosition(b) & Node.DOCUMENT_POSITION_FOLLOWING);
    }),
  ).toBe(true);
  await page.goto("/refs/#not-seen");
  const top = await page.locator("#not-seen > .wanted").evaluate((e) => e.getBoundingClientRect().top);
  expect(top).toBeGreaterThanOrEqual(0);
  await page.goto("/refs/");
  // the first unseen work of the page, so that the test survives the day somebody reads it
  const unseen = await page.locator("ol.unseen > li").first().getAttribute("id");
  const badge = page.locator(`#${unseen.replace("unseen-", "ref-")} a.badge`, { hasText: "not yet seen" });
  await badge.click();
  await expect(page).toHaveURL(new RegExp(`#${unseen}$`));
  await expect(page.locator(`#${unseen}`)).toContainText("Would settle:");
  await expect(page.locator("#reflist a.badge", { hasText: "not yet seen" })).toHaveCount(
    await page.locator("ol.unseen > li").count(),
  );
  expect(w.foreign).toEqual([]);
  expect(w.errors).toEqual([]);
});

test("Lean roadmap: the summary, what it counts, item pages have a Lean section", async ({ page, baseURL }) => {
  test.skip(NO_AUDIT, NO_AUDIT_WHY);
  const w = watch(page, baseURL);
  await page.goto("/lean/");
  await expect(page.locator("h1")).toHaveText("Lean 4 formalization of homotopy groups of spheres: roadmap");
  await expect(page.locator("main")).toContainText("Nothing here is “proved in Lean” while its proof has a sorry");
  // every notion is a definition, so the page does not speak of placeholders (Konrad, 2026-12-16); other projects' rules may
  const noPlaceholder = async (selectors) => {
    for (const s of selectors) await expect(page.locator(s).first()).not.toContainText(/placeholder/i);
  };
  await noPlaceholder([".lede", "nav.subnav", ".lean-summary"]);
  const cards = page.locator(".cards.lean-summary .card");
  await expect(cards).toHaveCount(3);
  // proved first, then what is stated but not proved, and the counts add up to every statement
  await expect(cards.nth(0).locator("h3")).toHaveText(/^\d+ formally proved with Lean$/);
  await expect(cards.nth(1).locator("h3")).toHaveText(/^\d+ formalized with Lean, not proved yet$/);
  await expect(cards.nth(2).locator("h3")).toHaveText(/^\d+ statement not formalized here$/);
  // every card is a link to where its statements are listed (Konrad, 2026-12-07)
  const hrefs = await cards.locator("h3 > a").evaluateAll((as) => as.map((a) => a.getAttribute("href")));
  expect(hrefs).toEqual(["#proved", "/lean/statements/", "/lean/statements/#skipped"]);
  await cards.nth(0).locator("h3 > a").click();
  await expect(page).toHaveURL(/#proved$/);
  await expect(page.locator("#proved")).toHaveText("Proved in Lean");
  // the catalogue on pages of its own (SPEC §13.50); an old address of each kind still arrives
  for (const [anchor, path] of [
    ["effort-arend_lib_homotopy", "/lean/elsewhere/"],
    ["glossary", "/lean/definitions/"],
    ["lean-def-StableStem", "/lean/definitions/"],
    ["atlas-classical_su", "/lean/statements/su/"],
    ["skipped", "/lean/statements/"],
  ]) {
    await page.goto(`/lean/#${anchor}`);
    await expect(page).toHaveURL(new RegExp(`${path}#${anchor}$`));
    await expect(page.locator(`#${anchor}`)).toBeInViewport();
    await page.goto("about:blank");
  }
  await page.goto("/lean/statements/");
  // an open value without a bound has nothing to state: listed apart, not among the missing statements (Konrad, 2026-12-18)
  await expect(page.locator("#open-values")).toHaveText("Open values");
  await expect(page.locator("#open-values + p")).toContainText(/^\d+ values? of the atlas (is|are) open/);
  await expect(page.locator("#open-values ~ ul").first().locator("li a").first()).toBeVisible();
  await expect(page.locator("#skipped ~ .tablewrap").first()).not.toContainText("The value is open");
  await page.goto("/lean/definitions/");
  await noPlaceholder(["#glossary + p", "#toolchain + dl"]);
  await expect(page.locator("#toolchain + dl")).toContainText("mathlib");
  await expect(page.locator("#toolchain + dl")).toContainText(/TauCeti\s*main-\d{4}-\d{2}-\d{2}/);
  await expect(page.locator("#glossary + p")).toContainText("this project defines it");
  await page.goto("/lean/elsewhere/");
  // the other proof systems come in three groups, homotopy type theory first (Konrad, 2026-12-16)
  await expect(page.locator("#other-systems ~ h3")).toHaveText([
    "HoTT",
    "Lean (also older Lean/mathlib versions)",
    "Other",
  ]);
  await expect(
    page
      .locator("#other-hott ~ .tablewrap")
      .first()
      .locator("#effort-arend_lib_homotopy, #effort-rzk_shott, #effort-unimath_circle_ktheory"),
  ).toHaveCount(3);
  await page.goto("/motivic-stable/f/rso_first_stem/");
  await expect(page.locator("h2#lean + dl.facts")).toContainText("lean/AtlasOfSpheres/");
  // the C₂ stable stems are a real definition (EquivariantStable.lean)
  await page.goto("/c2-stable/t/araki_iriye_low_stems/");
  await expect(page.locator("h2#lean + dl.facts")).toContainText("lean/AtlasOfSpheres/");
  // every value of a table links to its own statement, on the table's Lean page (SEO audit 2026-12-07)
  const cell = page.locator('td a[href*="/lean/#lean-"]').first();
  const href = await cell.getAttribute("href");
  await page.goto(href);
  await expect(page.locator(`#${href.split("#")[1]} pre`)).toContainText("C2StablePi");
  // a family on mathlib's homotopy groups only, proved with TauCeti, and an entry without a statement, with the reason
  await page.goto("/classical-unstable/f/pi_i_s1_vanishing/");
  await expect(page.locator("h2#lean + dl.facts")).toContainText("lean/AtlasOfSpheres/");
  await expect(page.locator("#lean-pi_i_s1_vanishing")).toContainText("theorem pi_i_s1_vanishing");
  // the top of the trust ladder (Konrad, 2026-12-07: no expert review): every Lean statement proved, so the badge, a link
  // to the Lean section
  await expect(page.locator(".badge.lean_proved")).toHaveText("proved in Lean");
  await expect(page.locator(".badge.lean_proved")).toHaveAttribute(
    "href",
    "/classical-unstable/f/pi_i_s1_vanishing/#lean",
  );
  await expect(page.locator("main")).not.toContainText("expert reviewed");
  // a table cell's statement shows its proof and says whether it is proved (Konrad, 2026-12-07: "by …" read as nothing);
  // the statements are on the table's Lean page, the lemma the proof names in the glossary on /lean/
  await page.goto("/classical-unstable/t/toda_unstable_table/");
  const lp = "/classical-unstable/t/toda_unstable_table/lean/";
  await expect(page.locator(`td a[href="${lp}#lean-toda_unstable_table-n1_i1"]`)).toHaveText("✓ proved in Lean");
  await expect(page.locator(`td a[href="${lp}#lean-toda_unstable_table-n2_i6"]`)).toHaveText(
    "proof not yet formalized",
  );
  await expect(page.locator('h2#lean ~ p a[href="/classical-unstable/t/toda_unstable_table/lean/"]')).toHaveCount(1);
  await page.locator(`td a[href="${lp}#lean-toda_unstable_table-n1_i1"]`).click();
  await expect(page).toHaveURL(new RegExp(`${lp}#lean-toda_unstable_table-n1_i1$`));
  const n1i1 = page.locator("#lean-toda_unstable_table-n1_i1");
  await expect(n1i1).toBeVisible();
  await expect(n1i1.locator(".lean-proof")).toContainText("✓ proved");
  await expect(n1i1.locator("pre")).toContainText("exact spherePi_one_one");
  await expect(n1i1.locator("pre")).not.toContainText("…");
  await expect(page.locator("#lean-toda_unstable_table-n2_i6 .lean-proof")).toContainText("proof not yet formalized");
  await expect(page.locator("#lean-toda_unstable_table-n2_i6 pre")).toContainText("sorry");
  await n1i1.locator('pre a[href="/lean/definitions/#lean-def-spherePi_one_one"]').click();
  await expect(page).toHaveURL(/\/lean\/definitions\/#lean-def-spherePi_one_one$/);
  await expect(page.locator("#lean-def-spherePi_one_one")).toBeVisible();
  await expect(page.locator("#lean-def-spherePi_one_one")).toContainText("Circle.fundamentalGroupMulEquiv");
  // an item whose value is open has no statement (pi_1_0_of_s_2_1 stood here until it got one, 2026-12-18)
  await page.goto("/motivic-unstable/e/spec_z_pi_3_2_of_s_3_2/");
  await expect(page.locator("h2#lean + p")).toContainText("No Lean statement");
  await expect(page.locator(".badge.lean_proved")).toHaveCount(0);
  expect(w.foreign).toEqual([]);
  expect(w.errors).toEqual([]);
});

test("the sections beside the long pages", async ({ browser, baseURL }, testInfo) => {
  testInfo.setTimeout(90_000); // some thirty pages, a few of them over a megabyte
  // Links only: everything below runs with JavaScript off.
  const ctx = await browser.newContext({ baseURL, javaScriptEnabled: false });
  const page = await ctx.newPage();
  const w = watch(page, baseURL);
  for (const path of [
    "/open/",
    "/open/groups/",
    "/lean/",
    "/lean/definitions/",
    "/lean/elsewhere/",
    "/notes/",
    "/techniques/",
    "/corrections/",
    "/maps/",
    "/tables/",
    "/tools/others/",
    "/about/",
    "/conventions/",
    "/data/",
    "/news/",
    "/progress/",
    "/tools/",
    "/tools/speed/",
    "/open/solved/",
    "/notes/image-of-j/",
    "/ext/",
    "/ext/explainer/",
    "/ext/classical/",
    "/ext/motivic-c/",
    "/ext/large/",
    "/ext/odd/",
    "/ext/odd/3/",
    "/ext/motivic-r/",
    "/ext/motivic-r/classes/",
    "/ext/mod-tau/",
    "/real-forms/",
  ]) {
    await page.setViewportSize({ width: 1280, height: 900 });
    await page.goto(path);
    const sn = page.locator("main.sided > nav.lcars.side"); // the sections; a row of other pages may stand above
    await expect(sn).toBeVisible();
    await expect(page.locator("main > :first-child")).toHaveClass(/subnav/); // right below the main menu
    const hrefs = await sn.locator("a.lc").evaluateAll((as) => as.map((a) => a.getAttribute("href")));
    expect(hrefs.length).toBeGreaterThan(1);
    for (const h of hrefs) {
      expect(h).toMatch(/^#/);
      await expect(page.locator(`[id="${h.slice(1)}"]`), `${path}${h}`).toHaveCount(1); // every anchor lands
    }
    // keyboard: a focused link opens its section with Enter
    const last = sn.locator("a.lc").last();
    await last.focus();
    await page.keyboard.press("Enter");
    await expect(page).toHaveURL(new RegExp(`${hrefs.at(-1)}$`));
    await expect(page.locator(`[id="${hrefs.at(-1).slice(1)}"]`)).toBeInViewport();
    // a phone: the rows wrap, nothing sticks out sideways
    await page.setViewportSize({ width: 375, height: 812 });
    const box = await sn.boundingBox();
    expect(box.x + box.width).toBeLessThanOrEqual(375);
    // the dark theme: the panel follows the site's colours (on a phone; beside a wide page there is no panel)
    await page.emulateMedia({ colorScheme: "dark" });
    expect(await sn.evaluate((n) => getComputedStyle(n).backgroundColor)).toBe("rgb(26, 31, 36)");
    await page.emulateMedia({ colorScheme: "light" });
  }
  expect(w.foreign).toEqual([]);
  expect(w.errors).toEqual([]);
  await ctx.close();
});

test("the real forms: 17 exceptional ones, with the homotopy groups of the maximal compact subgroup", async ({ page, baseURL }) => {
  const w = watch(page, baseURL);
  await page.goto("/real-forms/");
  await expect(page.locator("#exceptional ~ .tablewrap").first().locator("tbody tr")).toHaveCount(17);
  // E8(8) has K = Spin(16)/(Z/2): pi_1 = Z/2, pi_7 = Z, pi_15 = Z + Z
  const e8 = page.locator("#type-8 + .tablewrap tbody tr");
  await expect(e8).toHaveCount(23);
  for (const [i, tex] of [[1, "Z/2"], [7, "Z"], [15, "Z^2"]])
    expect((await e8.nth(i - 1).locator("td").nth(1).innerText()).replace(/\s/g, "")).toBe(tex);
  await page.goto("/exceptional/");
  await expect(page.locator('#real-forms ~ p a[href="/real-forms/"]').first()).toBeVisible();
  expect(w.errors).toEqual([]);
});

test("a large grid is drawn in two steps; the rest comes past the edge, with the whole grid, or for a linked cell", async ({
  page,
  baseURL,
}) => {
  const w = watch(page, baseURL);
  const rows = page.locator("#grid tbody tr");
  const cell = page.locator('#grid button.cell[aria-label^="i = 36, n = 35:"]');
  const open = async (hash = "") => {
    await page.goto("about:blank");
    await page.goto(`/classical-unstable/${hash}`);
    await expect(page.locator("html")).toHaveAttribute("data-grid", "ready");
  };
  await open("#cell=2_3");
  await expect(rows).toHaveCount(35);
  await expect(page.locator("#grid caption")).toContainText("Drawn up to k = 73 and n = 35 so far");
  await expect(page.locator("#grid td.selected")).toHaveCount(1);
  // a cell in the first part, at its edge; then past the edge: the rest is drawn and the cell only moves with the pan
  await open("#sel=35_36");
  await expect(rows).toHaveCount(35);
  const map = page.locator(".gridwrap.map");
  const top = async () => (await cell.boundingBox()).y - (await map.boundingBox()).y; // focus may scroll the page
  const before = await top();
  await map.focus();
  await page.keyboard.press("ArrowUp");
  await expect(rows).toHaveCount(90);
  await expect(page.locator("#grid thead th")).toHaveCount(92);
  await expect(page.locator("#grid caption")).not.toContainText("Drawn up to");
  await expect.poll(async () => Math.round((await top()) - before)).toBe(80);
  await expect(page.locator("#grid td.selected button")).toHaveAttribute("aria-label", /^i = 36, n = 35:/);
  await expect(page.locator(".map-rows span.selected")).toHaveText("35");
  await open();
  await page.getByRole("button", { name: "Show the whole grid" }).click();
  await expect(rows).toHaveCount(90);
  await open("#cell=60_119");
  await expect(rows).toHaveCount(90);
  await map.scrollIntoViewIfNeeded();
  await expect(page.locator("#grid td.selected")).toBeInViewport();
  expect(w.errors).toEqual([]);
});

test("on a phone a large grid starts with a corner and grows in two steps", async ({ browser, baseURL }) => {
  const ctx = await browser.newContext({ baseURL, viewport: { width: 390, height: 844 }, hasTouch: true });
  const page = await ctx.newPage();
  const rows = page.locator("#grid tbody tr");
  await page.goto("/classical-unstable/");
  await expect(page.locator("html")).toHaveAttribute("data-grid", "ready");
  await expect(rows).toHaveCount(20);
  await expect(page.locator("#grid caption")).toContainText("Drawn up to k = 24 and n = 20 so far");
  await page.locator(".gridwrap.map").scrollIntoViewIfNeeded();
  await expect(page.locator("#grid td[data-start]")).toBeInViewport();
  // past the right edge: the part a wide screen starts with; the button draws all of it
  await page.locator(".gridwrap.map").focus();
  for (let i = 0; i < 40 && (await rows.count()) === 20; i++) await page.keyboard.press("ArrowRight");
  await expect(rows).toHaveCount(35);
  await page.getByRole("button", { name: "Show the whole grid" }).click();
  await expect(rows).toHaveCount(90);
  // a linked cell outside the corner is drawn and in view
  await page.goto("about:blank");
  await page.goto("/classical-unstable/#sel=35_36");
  await expect(rows).toHaveCount(35);
  await expect(page.locator("#grid td.selected")).toBeInViewport();
  await ctx.close();
});

test("open cells of the larger spheres: on a second page, where the drawer leads", async ({ page }) => {
  // The address of a cell far out draws the whole grid: 3 seconds here, more than 15 on a busy or slow machine (CI, 2026-12-26).
  test.setTimeout(75_000);
  await page.addInitScript(() => {
    new MutationObserver(() => {
      if (window.gridAtDrawer === undefined && document.querySelector('#drawer a[href^="/open/"]'))
        window.gridAtDrawer = document.querySelectorAll("#grid td.selected").length;
    }).observe(document, { subtree: true, childList: true });
  });
  await page.goto("/classical-unstable/#cell=36_91");
  await expect(page.locator('#drawer a[href^="/open/"]').first()).toHaveAttribute(
    "href",
    "/open/classical-unstable/larger-spheres/#cell-classical_unstable-36_91",
    { timeout: 45_000 },
  );
  // the drawer with the answer first, then the rest of the grid, with the cell inside the map's box
  expect(await page.evaluate(() => window.gridAtDrawer)).toBe(0);
  await expect(page.locator("#grid td.selected")).toHaveCount(1, { timeout: 45_000 });
  const inside = () =>
    page.evaluate(() => {
      const [cell, map] = ["#grid td.selected", ".gridwrap"].map((q) => document.querySelector(q).getBoundingClientRect());
      return cell.left >= map.left && cell.right <= map.right && cell.top >= map.top && cell.bottom <= map.bottom;
    });
  await expect.poll(inside, { timeout: 45_000 }).toBe(true);
  await page.goto("/open/classical-unstable/larger-spheres/");
  await expect(page.locator('tr[id="cell-classical_unstable-36_91"]')).toHaveCount(1);
});

test("Techniques under Notes, where to start; wild guesses beside the open cells", async ({ browser, baseURL }) => {
  const ctx = await browser.newContext({ baseURL, javaScriptEnabled: false });
  const page = await ctx.newPage();
  const w = watch(page, baseURL);
  await page.setViewportSize({ width: 1280, height: 900 });
  // Techniques stands under Notes (Konrad, 2026-12-23): no entry of the menu, a button on both pages, Notes marked on its subpages
  await expect(page.locator('header.site nav a[href="/techniques/"]')).toHaveCount(0);
  for (const path of ["/notes/", "/techniques/", "/techniques/toda_brackets/"]) {
    await page.goto(path);
    await expect(page.locator('header.site nav a[aria-current="page"]')).toHaveAttribute("href", "/notes/");
    if (path !== "/techniques/toda_brackets/")
      await expect(page.locator('main > nav.subnav:not(.side) a[href="/techniques/"]')).toBeVisible();
  }
  await page.goto("/notes/");
  await expect(page.locator("nav.toc")).toHaveCount(0); // the old chapter list is gone
  // "Start here" (UX review 2026-12-07): the beginner notes in reading order, above the first chapter, each link landing
  const start = page.locator("section.start-here");
  await expect(start.locator("h2")).toHaveText("Start here");
  expect(await start.locator("li a").evaluateAll((as) => as.map((a) => a.getAttribute("href")))).toEqual([
    "/notes/degree_winding_number_orientation/",
    "/notes/stem_1_spin/",
    "/notes/hopf_invariant_linking_number/",
  ]);
  expect(
    await page.evaluate(
      () =>
        document
          .querySelector("section.start-here")
          .compareDocumentPosition(document.querySelector("h2[id^='notes-']")) & Node.DOCUMENT_POSITION_FOLLOWING,
    ),
  ).toBeTruthy();
  await start.getByRole("link", { name: /Stem 1/ }).click();
  await expect(page).toHaveURL(/\/notes\/stem_1_spin\/$/);
  await expect(page.locator("h1")).toContainText("Stem 1");
  // /open/ lists one page of open cells per atlas; on each, every open cell without a value has its wild guess beside
  // it, marked as such; a conjecture has none
  await page.goto("/open/");
  await expect(page.locator('#open-cells + p + ul a[href="/open/motivic-unstable/"]')).toHaveCount(1);
  await page.goto("/open/classical-unstable/");
  const guesses = page.locator("table.open-cells .open-guess");
  expect(await guesses.count()).toBeGreaterThan(100);
  await expect(guesses.first()).toContainText("⚂");
  await expect(guesses.first()).toContainText("wild guess, not mathematics:");
  await expect(page.locator("table.open-cells tr:has(.badge.conjecture) .open-guess")).toHaveCount(0);
  await page.goto("/open/motivic-unstable/");
  // Konrad's first example, π_{2,2}(S^{3,2}) over Spec ℤ (guessed 0), was proved 0 on 2026-12-06 and left the list;
  // the degree beside it, π_{3,2}(S^{3,2}) over Spec ℤ, is still open and guessed from the stable stem
  await expect(page.locator('table.open-cells tr:has(a[href="/motivic-unstable/s/3-2/#cell=3.2_2.2"])')).toHaveCount(0);
  const row = page
    .locator('table.open-cells tr:has(a[href="/motivic-unstable/s/3-2/#cell=3.2_3.2"])')
    .filter({ has: page.locator(".open-guess") });
  // (π^s_0, not π^s_0.?, since a complete value ranks before one with an unknown part, 2026-12-06; shown as its group ℤ,
  // read from the classical stable atlas, SPEC §13.24)
  // (plain HTML in KaTeX's fonts since M10: the blackboard Z, then the die)
  await expect(row.locator(".open-guess .guess-val")).toHaveText("Z⚂");
  expect(w.foreign).toEqual([]);
  expect(w.errors).toEqual([]);
  await ctx.close();
});

test("what's new, the source tables, the release in the footer, and the image of J as a bound (M10)", async ({
  page,
  request,
  baseURL,
}) => {
  const news = await (await request.get("/news/")).text();
  expect(news).toContain("v1.0.0, the first stable release — planned");
  expect(news).toContain("v0.2.0 — 7 December 2026");
  expect(news).toContain("v0.1.0 — 6 December 2026");
  // the footer of every page names the release (or "Unreleased") and links to what's new
  expect(news).toMatch(
    /<footer>\s*<a class="v" href="\/news\/">(Unreleased|v\d+\.\d+\.\d+(\+\d+)?)<\/a><span class="build">commit /,
  );
  const tables = await (await request.get("/tables/")).text();
  const rows = [...tables.matchAll(/<tr id="table-([a-z0-9_]+)">/g)].map((m) => m[1]);
  expect(rows.length).toBeGreaterThan(30);
  expect(rows).toContain("toda_unstable_table");
  for (const id of rows.slice(0, 5))
    expect(tables).toMatch(new RegExp(`<tr id="table-${id}"><td><a href="/[a-z0-9-]+/t/${id}/">`));
  // the image of J is a summand of known groups in stems 15–87: "bound only", not an open problem
  const fam = await (await request.get("/classical-stable/f/adams_image_of_j_summand/")).text();
  expect(fam).toContain(">bound only</span>");
  for (const path of ["/open/", "/open/groups/"])
    expect(await (await request.get(path)).text(), path).not.toContain("adams_image_of_j_summand");
  // in the drawer of stem 23 the summand ℤ/65520 is a bound beside the known group, not "open / unknown"
  const { errors } = watch(page, baseURL);
  await page.goto("/classical-stable/#cell=_.23");
  const drawer = page.locator("#drawer");
  await expect(drawer).toContainText("65520");
  await expect(drawer).toContainText("bound only; the group is the value above");
  await expect(drawer).not.toContainText("open / unknown");
  // the value's item has Lean statements, and the drawer links to them (a table's are on its Lean page)
  await expect(drawer.locator('a[href$="#lean"], a[href$="/lean/"]').first()).toContainText("in Lean 4");
  // the console says in words what the coefficient buttons do, and links to the legend
  await expect(page.locator('nav.lcars [data-coef="comp"]')).toContainText("complete at p");
  await expect(page.locator('nav.lcars a[href="/conventions/#legend-of-the-grid"]')).toBeVisible();
  expect(errors).toEqual([]);
});

test(
  "pages of sane size: no page above 2 MB, the grid's data in a shared module, values for readers without " +
    "JavaScript (M10)",
  async ({ browser, request, baseURL }) => {
    // the largest pages: the home page (it shows the classical unstable atlas) and the big atlases
    for (const p of ["/", "/classical-unstable/", "/motivic-stable/", "/classical-stable/", "/open/"]) {
      const r = await request.get(p);
      expect(r.ok(), p).toBeTruthy();
      expect((await r.body()).length, p).toBeLessThan(2 * 1024 * 1024);
    }
    // with JavaScript: the grid's data is one module per atlas beside app.js, its name hashed; / and its atlas share it
    const ctx = await browser.newContext({ baseURL });
    const page = await ctx.newPage();
    const w = watch(page, baseURL);
    const modules = [];
    page.on("request", (r) => {
      if (/\/assets\/data\//.test(r.url())) modules.push(new URL(r.url()).pathname);
    });
    for (const p of ["/", "/classical-unstable/"]) {
      await page.goto(p);
      await expect(page.locator("html[data-grid=ready]")).toHaveCount(1);
      await expect(page.locator("#grid button.cell").first()).toBeVisible();
    }
    const grids = [...new Set(modules)];
    expect(grids).toHaveLength(1);
    expect(grids[0]).toMatch(/^\/assets\/data\/classical-unstable\.[0-9a-f]{12}\.js$/);
    // simple values are plain HTML in KaTeX's fonts, no KaTeX markup
    const cell = page.locator("#grid button.cell .katex").first();
    await expect(cell).toHaveClass(/ktx/);
    expect(await cell.evaluate((e) => getComputedStyle(e).fontFamily)).toMatch(/^KaTeX_Main/);
    expect(w.foreign).toEqual([]);
    expect(w.errors).toEqual([]);
    await ctx.close();
    // without JavaScript: the static grid of the default view, each value also as plain text, linked to its source
    const nojs = await browser.newContext({ baseURL, javaScriptEnabled: false });
    const np = await nojs.newPage();
    await np.goto("/");
    const a = np.locator('#grid a.cell[aria-label^="i = 4, n = 3:"]');
    await expect(a).toHaveAttribute("aria-label", /: Z\/2; proved/);
    // the value once in the page's text (the typeset ℤ/2, a Z in the font of ℤ), its plain form only in the link's name
    // (SEO audit 2026-12-07: a hidden copy made extracted text read "Z/2Z/2")
    await expect(a.locator(".sr-only")).toHaveCount(0);
    expect(await a.textContent()).toBe("Z/2");
    expect(await np.locator("#grid a.cell").count()).toBeGreaterThan(500);
    // the console's JavaScript rows stay out (assets/nojs.css), the atlas links show, on a phone unfolded
    for (const vp of [
      { width: 1280, height: 800 },
      { width: 390, height: 800 },
    ]) {
      await np.setViewportSize(vp);
      for (const n of await np.locator("nav.lcars [data-js]").all()) await expect(n).toBeHidden();
      await expect(np.locator("nav.lcars .lc-row:not([data-js])").first()).toBeVisible();
    }
    await nojs.close();
  },
);

test(
  "values read as what they are: partial, hypotheses, weight 0 over ℂ, ⊗ℚ, normalized, guesses (UX review " +
    "2026-12-06)",
  async ({ page, baseURL }) => {
    const { errors } = watch(page, baseURL);
    const drawer = page.locator("#drawer");
    const dd = (k) => drawer.locator("dt", { hasText: new RegExp(`^${k}$`) }).locator("xpath=following-sibling::dd[1]");
    // ℤ view: π₅₀(S¹⁷) has only a 3-primary 0 and a rationalized 0; the cell is muted, the drawer says so
    await page.goto("/classical-unstable/#cell=17_50");
    const c50 = page.locator('#grid button.cell[aria-label^="i = 50, n = 17:"]');
    await expect(c50).toHaveClass(/partial/);
    await expect(c50).toHaveAttribute("aria-label", /not catalogued integrally; only 0/);
    await expect(dd("Value")).toHaveText("not catalogued integrally");
    await expect(dd("Localized value")).toContainText("3-complete value");
    await expect(dd("Status")).toHaveText("proved in the literature (the 3-complete value)");
    // the localization's note is typeset, not raw TeX
    await page.goto("/classical-unstable/?coef=Q#cell=17_50");
    await expect(dd("Localized")).toContainText("rationalized value");
    await expect(drawer).not.toContainText("$\\mathbb");
    await expect(drawer).not.toContainText("zero sheaf");
    // π_{8,5}(S^{5,3}) = ℤ/12·W needs k infinite and char ≠ 2: the Base row says so, the cell carries †
    // (π_{6,4}(S^{3,2}), the earlier example, now leads with Asok–Fasel's integral bound and shows ∧₃ ℤ/3 beside it)
    await page.goto("/motivic-unstable/s/5-3/#cell=5.3_8.5");
    await expect(dd("Base")).toContainText("perfect field k, with k infinite, char");
    await expect(page.locator("#grid td.selected .glyph .hyp")).toHaveText("†");
    // motivic stable over ℂ, weight 0: the classical stem, not π^s_3; the family's writing stays in the drawer
    await page.goto("/motivic-stable/?base=C#cell=_.3.0");
    await expect(page.locator("#grid td.selected button.cell")).toHaveAttribute("aria-label", /: Z\/24; proved/);
    // (simple formulas are plain HTML in KaTeX's fonts since M10: ℤ reads "Z"; scripts carry a hidden ^ and _, so π^s_3
    // reads "π^s_3", SEO audit 2026-12-07)
    await expect(dd("Value")).toHaveText("Z/24");
    await expect(dd("As printed")).toContainText("π^s_3");
    await expect(dd("Read from")).toContainText("Stable stems");
    // a sheaf with no evaluation on the base names the base by its label, not its id (UX review 2026-12-07)
    await page.goto("/motivic-stable/?base=perfect_field#cell=_.6.6");
    const w66 = page.locator("#grid td.selected button.cell");
    await expect(w66).toHaveAttribute("aria-label", /^s = 6, w = 6: W\(perfect field k\); /);
    await expect(w66).not.toHaveAttribute("aria-label", /perfect_field/);
    // a rationalized value along a link is marked ⊗ℚ, not "="
    await page.goto("/motivic-unstable/s/1-1/#cell=1.1_2.0");
    const kq = drawer.locator("ul.links li li", { hasText: "(1)" }).first();
    await expect(kq).toContainText("⊗ℚ:");
    await expect(kq).not.toContainText(" = ");
    // stem 33 is (ℤ/2)⁵; the drawer keeps the table's (ℤ/2)³⊕(ℤ/2)²
    await page.goto("/classical-stable/#cell=_.33");
    await expect(page.locator('#grid button.cell[aria-label^="k = 33:"]')).toHaveAttribute(
      "aria-label",
      /^k = 33: \(Z\/2\)\^5;/,
    );
    await expect(dd("Value")).toHaveText("(Z/2)^5");
    await expect(dd("As printed")).toContainText("(Z/2)^3⊕(Z/2)^2");
    // stem 23 (Konrad, 2026-12-07): the cell shows the invariant factors, the drawer the summands by prime and both
    await page.goto("/classical-stable/#cell=_.23");
    const c23 = page.locator('#grid button.cell[aria-label^="k = 23:"]');
    await expect(c23).toHaveAttribute("aria-label", /^k = 23: Z\/65520 \+ Z\/24 \+ Z\/2;/);
    await expect(c23).toContainText("Z/65520⊕Z/24⊕Z/2");
    await expect(c23).not.toContainText("Z/13");
    await expect(dd("Value")).toHaveText("Z/16⊕Z/8⊕Z/2⊕Z/9⊕Z/3⊕Z/5⊕Z/7⊕Z/13");
    await expect(dd("In the grid")).toContainText("Z/65520⊕Z/24⊕Z/2");
    // a wild guess is never in a cell of the grid, only in the drawer, marked "not mathematics"
    // π_{2,0}(S^{4,3}): open / unknown (π_{1,0}(S^{4,3}) has its value since 2026-12-22, Du's `pi1_s1_gm_odd`)
    await page.goto("/motivic-unstable/s/4-3/#cell=4.3_2.0");
    await expect(page.locator("#grid .cell.guess")).toHaveCount(0);
    await expect(dd("Wild guess")).toContainText("not mathematics:");
    expect(errors).toEqual([]);
  },
);

test("proved in Lean per cell, an honest Completeness line, targets that are still open (UX review 2026-12-07)", async ({
  page,
  request,
  baseURL,
}) => {
  test.skip(NO_AUDIT, NO_AUDIT_WHY);
  const { errors } = watch(page, baseURL);
  const drawer = page.locator("#drawer");
  const dd = (k) => drawer.locator("dt", { hasText: new RegExp(`^${k}$`) }).locator("xpath=following-sibling::dd[1]");
  // π₃(S²) = ℤ: its cell of the Toda table is proved in Lean, though the table as a whole is not
  await page.goto("/classical-unstable/#cell=2_3");
  const c = page.locator('#grid button.cell[aria-label^="i = 3, n = 2:"]');
  await expect(c.locator(".lean-mark")).toHaveText("Lean");
  await expect(c).toHaveAttribute("aria-label", /; proved in Lean/);
  await expect(dd("Verification")).toContainText("proved in Lean");
  await expect(dd("Lean").locator("a")).toHaveAttribute("href", /#lean-toda_unstable_table-n2_i3$/);
  // π₆(S³) = ℤ/12: not proved in Lean, no mark (π₄(S³) since 2026-12-17, π₅(S³) since 2026-12-20)
  await page.goto("/classical-unstable/#cell=3_6");
  await expect(page.locator('#grid button.cell[aria-label^="i = 6, n = 3:"] .lean-mark')).toHaveCount(0);
  await expect(dd("Verification")).not.toContainText("proved in Lean");
  // both kinds of proof can be filtered (Konrad, 2026-12-16)
  const inLean = page.locator("#grid .cell.lean");
  const litOnly = page.locator('#grid .cell[data-status="proved"]:not(.lean)');
  const box = (v) => page.locator(`#controls input[name="status"][value="${v}"]`);
  await page.goto("/classical-unstable/?verif=checked&status=proved");
  await expect(box("lean")).toBeChecked();
  await expect(box("literature")).toBeChecked();
  await expect(box("own")).toBeChecked();
  expect(await inLean.count()).toBeGreaterThan(0);
  await expect(page.locator("#grid .cell.lean.filtered")).toHaveCount(0);
  await page.locator("details#filters > summary").click();
  await box("literature").uncheck();
  await box("own").uncheck();
  await expect(page).toHaveURL(/status=lean(&|$)/);
  await expect(page.locator('#grid .cell[data-status="proved"]:not(.lean):not(.filtered)')).toHaveCount(0);
  await expect(page.locator("#grid .cell.lean.filtered")).toHaveCount(0);
  await box("lean").uncheck();
  await box("literature").check();
  await expect(page.locator("#grid .cell.lean:not(.filtered)")).toHaveCount(0);
  expect(await litOnly.count()).toBeGreaterThan(0);
  await page.goto("/classical-unstable/#cell=3_4");
  // Completeness: a cell with only a p-primary or a rationalized value is not one "with a value"; the parts add up
  const line = await page.locator(".databox [data-complete] [data-view]:visible").textContent();
  expect(line).not.toContain("cells with a value");
  const total = Number(/of the (\d+) cells/.exec(line)[1]);
  const parts = [...line.slice(line.indexOf("):")).matchAll(/(\d+) (?:cells? )?(?:with|open)/g)].map((m) =>
    Number(m[1]),
  );
  expect(parts.reduce((a, b) => a + b, 0)).toBe(total);
  // /lean/: a proved target is not in the targets table; the JSON marks it
  const tj = await (await request.get("/lean/targets.json")).json();
  for (const t of tj.targets) expect(t.lean_proved).toBe(t.lean.length > 0 && t.lean.every((s) => s.lean_proved));
  const proved = tj.targets.filter((t) => t.lean_proved);
  expect(proved.length).toBeGreaterThan(0);
  expect(new Set(tj.targets.filter((t) => t.cell).map((t) => t.lean[0]?.decl)).size).toBe(
    tj.targets.filter((t) => t.cell).length,
  );
  await page.goto("/lean/#targets");
  const table = page.locator("#targets ~ .tablewrap").first();
  for (const t of proved) for (const s of t.lean) await expect(table).not.toContainText(s.decl);
  await expect(page.locator("#targets-proved")).toContainText("toda_unstable_table.n1_i1");
  // every target of the first table is one statement that is still open; the second table has none here
  for (const t of tj.targets.filter((x) => !x.lean_proved)) expect(t.lean.length).toBeLessThanOrEqual(1);
  // the proved list shows results, and a cell that a general theorem covers is in the fold
  await expect(page.locator("#proved-general")).toBeVisible();
  const pi3s2 = page.locator('a[href$="#lean-toda_unstable_table-n2_i3"]').first();
  await expect(page.locator("#proved-instances").locator(pi3s2)).toHaveCount(1);
  await expect(page.locator("#covers + ul > li")).toHaveCount(5);
  expect(errors).toEqual([]);
});

test("phones, the concept map, open problems first, the start cell, new notes, a Lean proof (UX review 2026-12-07)", async ({
  browser,
  page,
  request,
  baseURL,
}) => {
  const { errors } = watch(page, baseURL);
  // The concept map: every atlas a box linking its atlas, every map a label linking /maps/; standalone as an SVG file
  await page.goto("/maps/");
  const map = page.locator("figure.concept-map svg");
  await expect(map.locator('a[href="/classical-unstable/"]')).toHaveCount(1);
  await expect(map.locator('a[href="/maps/stab_classical/"]')).toContainText("Suspension");
  await expect(page.locator("figure.concept-map figcaption a")).toHaveAttribute("href", "/assets/atlas-map.svg");
  const svg = await request.get("/assets/atlas-map.svg");
  expect(svg.ok()).toBe(true);
  expect(await svg.text()).toContain('<svg xmlns="http://www.w3.org/2000/svg"');
  // every atlas has a box on both pictures; the floors stand on /maps/ only, and as a file (SPEC §13.55)
  for (const picture of ["figure.concept-map", "figure.floor-map"])
    await expect(page.locator(`${picture} svg a.cm-node`)).toHaveCount(21);
  await expect(page.locator("figure.floor-map svg")).toContainText("with involution");
  for (const href of await page.locator("figure.concept-map a.cm-lab").evaluateAll((as) => as.map((a) => a.getAttribute("href"))))
    if (href.startsWith("/maps/#")) await expect(page.locator(href.slice("/maps/".length))).toHaveCount(1);
  expect((await request.get("/assets/atlas-floors.svg")).ok()).toBe(true);
  await page.goto("/");
  await expect(page.locator("figure.floor-map")).toHaveCount(0);
  await expect(page.locator("figure.concept-map")).toHaveCount(1);
  // /open/: a table of the problems not settled; the settled ones on /open/solved/, their old anchors kept (Konrad, 2026-12-23)
  await page.goto("/open/");
  const unsettled = await page.locator("section.problem").count();
  expect(unsettled).toBeGreaterThan(0);
  await expect(page.locator("section.problem h3").locator(".badge.open_unknown, .badge.conditional")).toHaveCount(unsettled);
  await expect(page.locator("table.problem-table tbody tr")).toHaveCount(unsettled);
  const solved = page.locator("li#problem-hopf_invariant_one a");
  await expect(solved).toHaveAttribute("href", "/open/solved/#problem-hopf_invariant_one");
  await solved.click();
  await expect(page.locator("h2#problem-hopf_invariant_one")).toBeInViewport();
  const settled = await page.locator("section.problem").count();
  await expect(page.locator("section.problem h2").locator(".badge.proved, .badge.refuted")).toHaveCount(settled);
  // The grid opens at its start cell, π₁(S¹), inside the visible part of its box
  await page.goto("/classical-unstable/");
  const start = page.locator("#grid td[data-start]");
  await expect(start).toHaveCount(1);
  const [w, r] = [await page.locator(".gridwrap").boundingBox(), await start.boundingBox()];
  expect(r.y).toBeGreaterThanOrEqual(w.y - 1);
  expect(r.y + r.height).toBeLessThanOrEqual(w.y + w.height + 1);
  // Notes: E8 and 240, K₃(ℤ), tmf; a heading shows a year only for a date of discovery
  await page.goto("/notes/");
  for (const id of ["e8_and_240", "k3_of_the_integers", "tmf_and_24"])
    await expect(page.locator(`li[id="${id}"] > a[href="/notes/${id}/"]`)).toHaveCount(1);
  await expect(page.locator("#k3_of_the_integers .note-year")).toHaveText("1976");
  await expect(page.locator("#k3_and_twenty_four .note-year")).toHaveCount(0);
  // /contribute/: a Lean proof, by pull request or as a source
  await page.goto("/contribute/");
  await expect(page.locator("#lean-proof")).toContainText("sorry");
  expect(errors).toEqual([]);
  // A phone: no page is wider than its screen (the form, long identifiers, long formulas, the concept map's own box)
  const ctx = await browser.newContext({ viewport: { width: 375, height: 812 }, isMobile: true });
  const phone = await ctx.newPage();
  for (const p of [
    "/",
    "/contribute/",
    "/open/",
    "/lean/",
    "/notes/",
    "/corrections/",
    "/corrections/aww_conjecture_5_2_10_subscript/",
    "/maps/",
    "/maps/c2_stable_realization/",
    "/notes/beyond_c2_a_torsion_period/",
    "/conventions/",
    "/classical-unstable/f/pi_i_s1_vanishing/",
  ]) {
    await phone.goto(p);
    expect([p, await phone.evaluate(() => document.documentElement.scrollWidth)]).toEqual([p, 375]);
  }
  await ctx.close();
});

test(
  "conventions: the bases, from the data, each opening its atlases over it; the maps say Betti and Φ^{C₂} (UX " +
    "review 2026-12-07)",
  async ({ browser, baseURL }) => {
    const ctx = await browser.newContext({ baseURL, javaScriptEnabled: false });
    const page = await ctx.newPage();
    const w = watch(page, baseURL);
    await page.goto("/conventions/");
    const sec = page.locator("h2#bases");
    await expect(sec).toHaveText("Bases");
    for (const t of ["Spec ℤ and Spec ℤ₍ₚ₎.", "Finite fields.", "Characteristic 2.", "p-adic fields."])
      await expect(page.locator("main strong", { hasText: t })).toHaveCount(1);
    // the table is the data's: one row per base an atlas shows, Spec ℤ₍ₚ₎ on the motivic stable atlas alone
    const rows = page.locator("table.bases tbody tr");
    expect(await rows.count()).toBeGreaterThanOrEqual(15);
    await expect(page.locator("tr#base-Spec_Z_p td:nth-child(2) a")).toHaveCount(1);
    await expect(page.locator("tr#base-Spec_Z_p td:nth-child(2) a")).toHaveAttribute(
      "href",
      "/motivic-stable/?base=Spec_Z_p",
    );
    await expect(page.locator("tr#base-char2_field td:nth-child(3)")).toHaveText("—"); // not below "perfect field k"
    await expect(page.locator("tr#base-F_q td:nth-child(3)")).toContainText("perfect field");
    await expect(page.locator("table.bases")).not.toContainText("$");
    // the map table names the geometric fixed points and Betti realization
    const maps = page.locator("h2#maps ~ .tablewrap table, h2#maps ~ table").first();
    await expect(maps).toContainText("complex (Betti) realization");
    await expect(maps).toContainText("geometric fixed points Φ");
    // a base link opens the atlas over that base
    await page.locator('tr#base-F_q td:nth-child(2) a[href^="/motivic-stable/"]').click();
    await expect(page).toHaveURL(/\/motivic-stable\/\?base=F_q$/);
    expect(w.errors).toEqual([]);
    await ctx.close();
  },
);

test("citing: a cell, an item page, the atlas; atlas.json names its build; Source, Reliability, Completeness", async ({
  page,
  context,
  request,
  baseURL,
}) => {
  const w = watch(page, baseURL);
  await context.grantPermissions(["clipboard-read", "clipboard-write"]);
  const today = await page.evaluate(() => {
    const d = new Date();
    return `${d.getFullYear()}-${String(d.getMonth() + 1).padStart(2, "0")}-${String(d.getDate()).padStart(2, "0")}`;
  });
  // the drawer: "Cite this cell", with the cell's canonical address (the sphere's page, the base), release, commit, today
  await page.goto("/motivic-unstable/?base=C#cell=3.2_6.4");
  const cite = page.locator("#drawer details.cite-cell");
  await cite.locator("summary").click();
  await expect(cite.locator(".cite-plain")).toContainText(
    "π_{6,4}(S^{3,2}) over ℂ, motivic unstable. In: Atlas of Spheres, release ",
  );
  await expect(cite.locator(".cite-plain")).toContainText(
    `/motivic-unstable/s/3-2/?base=C#cell=3.2_6.4 (accessed ${today}).`,
  );
  const bib = cite.locator("pre");
  await expect(bib).toContainText("@misc{spheres:motivic_unstable:3.2_6.4,");
  await expect(bib).toContainText("$\\pi_{6,4}(S^{3,2})$ over $\\mathbb{C}$, motivic unstable");
  await expect(bib).toContainText(`urldate      = {${today}}`);
  await cite.getByRole("button", { name: "Copy BibTeX" }).click();
  expect(await page.evaluate(() => navigator.clipboard.readText())).toBe(await bib.textContent());
  // the box under the grid, from the data; the completeness line follows the base
  const box = page.locator(".databox");
  await expect(box.locator("dt")).toHaveText(["Source", "Reliability", "Completeness"]);
  await expect(box).toContainText("by Claude");
  await expect(box.locator("[data-complete] [data-view]:visible")).toHaveCount(1);
  await expect(box.locator("[data-complete] [data-view]:visible")).toContainText("Over ℂ");
  await page.locator('nav.lcars button[data-base="R"]').click();
  await expect(box.locator("[data-complete] [data-view]:visible")).toContainText("Over ℝ");
  // a table page: its id, the ids of its rows, its @misc with today's access date
  await page.goto("/classical-stable/t/iwx_stable_stems_20_21/");
  await expect(page.locator("main nav.crumbs code.item-id").first()).toHaveText("iwx_stable_stems_20_21");
  await expect(page.locator("tr#cell-_\\.20 code.item-id")).toHaveText("_.20");
  await expect(page.locator("pre[data-accessed]")).toContainText("@misc{spheres:iwx_stable_stems_20_21,");
  await expect(page.locator("pre[data-accessed]")).toContainText(`urldate      = {${today}}`);
  // About: the atlas as a whole, from CITATION.cff
  await page.goto("/about/");
  await expect(page.locator("pre#cite-atlas")).toContainText("@misc{spheres,");
  // the logo's easter egg
  await expect(page.locator("img.about-logo")).toHaveAttribute("title", "Il faut imaginer Sisyphe heureux");
  await expect(page.locator("#cite-atlas-txt")).toContainText(
    "Konrad Völkel and the Atlas of Spheres Contributors. Atlas of Spheres, release ",
  );
  // the benchmark paragraph (research/llm-benchmark.md)
  await expect(page.locator("main")).toContainText("the idea is Max Völkel's");
  await expect(page.locator('main a[href="/lean/targets.json"]')).toHaveCount(1);
  await expect(page.locator("main")).toContainText("All of them are stated on definitions");
  // atlas.json starts with release, commit and the build's date, the commit date the footer shows
  const data = await (await request.get("/atlas.json")).json();
  expect(Object.keys(data).slice(0, 3)).toEqual(["release", "commit", "built"]);
  const footer = await page.locator("footer").textContent();
  expect(footer).toContain(`commit ${data.commit}`);
  if (data.built) expect(footer).toContain(`(${data.built})`);
  // who made the citation checks: the page's numbers are those of a count over the data (seven checks of exact
  // sequences by Claude once stood there as made by a person)
  const checks = ["entries", "families", "rules", "tables", "map_rules", "sequences"]
    .flatMap((k) => data[k])
    .filter((it) => it.verification.level === "citation_checked");
  const claudes = checks.filter((it) => /^claude/i.test(it.verification.by || "")).length;
  await expect(page.locator("main")).toContainText(
    claudes === checks.length
      ? `all ${checks.length} citation checks were made by Claude`
      : `${claudes} of the ${checks.length} citation checks were made by Claude`,
  );
  // /data/ (SPEC §13.26): the cells of the same build, one file for all atlases and one per atlas
  await expect(page.locator('nav[aria-label="Pages: About"] a[href="/data/"]')).toHaveText("Data");
  const cells = await (await request.get("/data/cells.json")).json();
  expect(cells.commit).toBe(data.commit);
  expect(cells.format_version).toBe(1);
  const one = await (await request.get("/data/classical-stable-cells.json")).json();
  expect(one.cells.find((c) => c.id === "_.3").shown.sections.integral.plain).toBe("Z/24");
  expect((await request.get("/data/cells.schema.json")).ok()).toBe(true);
  // every page ends with "Download raw data [JSON]" (its own file) and "Download PDF" (the print dialog; Konrad 2026-12-07)
  await page.goto("/classical-stable/t/toda_stable_stems/");
  const dl = page.locator(".downloads a.dl[download]");
  await expect(dl).toHaveText("Download raw data [JSON]");
  await expect(dl).toHaveAttribute("href", "/data/classical-stable/t/toda_stable_stems.json");
  // the same file in the head, for programs and agents that read the HTML
  await expect(page.locator('head link[rel="alternate"][type="application/json"]')).toHaveAttribute(
    "href",
    "/data/classical-stable/t/toda_stable_stems.json",
  );
  const item = await (await request.get("/data/classical-stable/t/toda_stable_stems.json")).json();
  expect([item.kind, item.item.id, item.commit]).toEqual(["table", "toda_stable_stems", data.commit]);
  expect(item.cells.some((c) => c.id === "_.3")).toBe(true);
  await expect(page.locator(".downloads button[data-print]")).toBeVisible();
  await page.evaluate(() => {
    window.print = () => {
      window.printed = true;
    };
  });
  await page.locator(".downloads button[data-print]").click();
  expect(await page.evaluate(() => window.printed)).toBe(true);
  // on paper: no buttons, a line with the page's address and the build instead
  await page.emulateMedia({ media: "print" });
  await expect(page.locator(".downloads")).toBeHidden();
  await expect(page.locator(".print-only")).toContainText("/classical-stable/t/toda_stable_stems/");
  await page.emulateMedia({ media: "screen" });
  await page.goto("/about/");
  await expect(page.locator(".downloads a.dl[download]")).toHaveCount(0); // a text page: the PDF only
  await expect(page.locator('head link[rel="alternate"][type="application/json"]')).toHaveCount(0);
  await expect(page.locator(".downloads button[data-print]")).toBeVisible();
  expect(w.errors).toEqual([]);
});

// ---------- the pull-request path and the Lean sources (docs/DECISIONS.md) ----------
// The repository is public since 2026-12-08: site/site.env sets PUBLIC_REPO, so /contribute/ and About offer pull
// requests and every Lean statement links its source. A second tree built with PUBLIC_REPO empty links nothing.
const REPO_URL = "https://github.com/konradvoelkel/spheres";

test("pull requests: /contribute/ and About offer them beside the form, with the rules and CONTRIBUTING.md", async ({
  page,
  baseURL,
}) => {
  const w = watch(page, baseURL);
  await page.goto("/contribute/");
  await expect(page.locator('nav[aria-label="Main"] a[href="/contribute/"]')).toHaveText("Contribute");
  const pr = page.locator("#pull-request");
  await expect(pr.locator("h2")).toHaveText("As a pull request");
  await expect(pr.locator(`a[href="${REPO_URL}"]`)).toHaveText("github.com/konradvoelkel/spheres");
  await expect(pr.locator(`a[href="${REPO_URL}/blob/main/CONTRIBUTING.md"]`)).toHaveText("CONTRIBUTING.md");
  await expect(pr).toContainText("a source with its locator");
  await expect(pr).toContainText("unverified until the cited statement has been read at its locator");
  await expect(pr).toContainText("CC0 1.0");
  await expect(page.locator("#pull-request ~ #find-source h2")).toHaveText("Find a source we have not seen");
  await page.goto("/about/");
  await expect(page.locator(`#contributing ~ p a[href="${REPO_URL}/blob/main/CONTRIBUTING.md"]`)).toBeVisible();
  await expect(page.locator("main")).toContainText("pull request");
  expect(w.errors).toEqual([]);
});

test("Lean sources: a statement links its file at the built commit and its line; the item's facts link the file", async ({
  page,
  request,
  baseURL,
}) => {
  const w = watch(page, baseURL);
  await page.goto("/classical-unstable/f/classical_degree/");
  const src = page.locator(".lean-stmt a.lean-src").first();
  const href = await src.getAttribute("href");
  expect(href).toMatch(new RegExp(`^${REPO_URL}/blob/[0-9a-f]{7,40}/lean/AtlasOfSpheres/.+\\.lean#L\\d+$`));
  // the commit in the link is the one the footer names, and the footer's commit links to the files at that commit
  // (to the repository for a build with local changes); "Source code" links to the repository
  const built = (await (await request.get("/atlas.json")).json()).commit;
  const commit = built.replace("+dirty", "");
  expect(href).toContain(`/blob/${commit}/`);
  const footerCommit = page.locator("footer a.commit");
  await expect(footerCommit).toHaveText(built);
  await expect(footerCommit).toHaveAttribute(
    "href",
    built.endsWith("+dirty") ? REPO_URL : `${REPO_URL}/tree/${commit}`,
  );
  await expect(page.locator("footer a.source")).toHaveAttribute("href", REPO_URL);
  if (!LIVE) {
    // the line holds the declaration
    const [, file, line] = href.match(/\/blob\/[0-9a-f]+\/(.+)#L(\d+)$/);
    const decl = (await page.locator(".lean-stmt pre").first().textContent()).match(
      /(?:theorem|lemma|def) ([\w.']+)/,
    )[1];
    expect(readFileSync(file, "utf8").split("\n")[Number(line) - 1]).toContain(decl.replace(/^.*\./, ""));
  }
  await expect(page.locator(`dl.facts a[href^="${REPO_URL}/blob/"] code`).first()).toHaveText(/^lean\//);
  expect(w.errors).toEqual([]);
});

test.describe("with PUBLIC_REPO empty", () => {
  // A second tree from the same bundle with PUBLIC_REPO empty; its pages are served in place of dist/'s. check.sh and CI build
  // it beside dist/ (site/build.sh, E2E_NO_REPO=1) and say so with the same variable here; without it the test builds it.
  const OUT = "build/e2e-no-repo";
  test.describe.configure({ mode: "serial" });
  test.skip(LIVE, "builds a tree locally");
  test.beforeAll(async ({}, testInfo) => {
    if (process.env.E2E_NO_REPO === "1") return;
    testInfo.setTimeout(180_000);
    const envFile = "build/e2e-no-repo.env";
    writeFileSync(envFile, readFileSync("site/site.env", "utf8").replace(/^PUBLIC_REPO=.*$/m, "PUBLIC_REPO="));
    execFileSync("node", ["web/build.mjs", "--env", envFile, "--out", OUT], {
      env: { ...process.env, SPHERES_WRITE: "0" },
      stdio: "ignore",
    });
  });
  const serve = (page, path) =>
    page.route(
      (u) => u.pathname === path,
      (route) =>
        route.fulfill({
          contentType: "text/html; charset=utf-8",
          body: readFileSync(join(OUT, path, "index.html"), "utf8"),
        }),
    );

  test("no page links the repository, /contribute/ offers no pull request, no Lean source link", async ({
    page,
    baseURL,
  }) => {
    const w = watch(page, baseURL);
    await serve(page, "/contribute/");
    await serve(page, "/about/");
    await page.goto("/contribute/");
    await expect(page.locator("#pull-request")).toHaveCount(0);
    await expect(page.locator('a[href*="github.com/konradvoelkel"]')).toHaveCount(0);
    // finding a source not yet seen is a way to contribute, with or without the form and the repository
    await expect(page.locator('#find-source a[href="/refs/#not-seen"]')).toBeVisible();
    await page.goto("/about/");
    await expect(page.locator("main")).not.toContainText("pull request");
    await expect(page.locator('a[href*="github.com/konradvoelkel"]')).toHaveCount(0);
    const linking = readdirSync(OUT, { recursive: true })
      .filter((f) => f.endsWith(".html"))
      .filter((f) => readFileSync(join(OUT, f), "utf8").includes("github.com/konradvoelkel/spheres"));
    expect(linking).toEqual([]);
    expect(w.foreign).toEqual([]);
    expect(w.errors).toEqual([]);
  });
});

// Out of staging (2026-12-07): robots of every kind may read the site, except the write path; /llms.txt points agents at
// the data files. Skipped for a staging build, which disallows everything.
test("robots.txt lets robots in and names the sitemap; /llms.txt points at the data", async ({ request }) => {
  const robots = await (await request.get("/robots.txt")).text();
  test.skip(robots.includes("Disallow: /\n"), "a staging build");
  expect(robots).toContain("User-agent: *\nContent-Signal: search=yes, ai-input=yes, ai-train=yes\nAllow: /\n");
  expect(robots).toContain("Disallow: /api/");
  expect(robots).toMatch(/^Sitemap: https:\/\/\S+\/sitemap\.xml$/m);
  // Bing's ownership check sits on the home page only
  expect(await (await request.get("/")).text()).toMatch(/<meta name="msvalidate\.01" content="[0-9A-F]{32}">/);
  expect(await (await request.get("/about/")).text()).not.toContain("msvalidate.01");
  const llms = await request.get("/llms.txt");
  expect(llms.ok()).toBe(true);
  const t = await llms.text();
  expect(t).toMatch(/^# Atlas of Spheres\n/);
  for (const f of ["/data/cells.json", "/data/classical-stable-cells.json", "/atlas.json"]) expect(t).toContain(f);
  expect(t).not.toContain("$");
  // every data file it names exists
  for (const m of t.matchAll(/\]\(https?:\/\/[^/]+(\/(?:data\/[^)]*\.json|atlas\.json))\)/g))
    expect((await request.get(m[1])).ok(), m[1]).toBe(true);
});

// The words of a page as a text extractor takes them from the HTML: every element's text, folded or visually hidden
// ones included, without KaTeX's TeX annotations, scripts and templates.
const extractedWords = (html) =>
  htmlText(html, { gap: " ", skip: ["annotation", "script", "style", "template"] })
    .split(/\s+/)
    .filter(Boolean).length;

// SEO audit 2026-12-07, fix 10: "In the other atlases" was 55 % of π₆₁ˢ's page (one line per cell, four rules for
// p = 2, 3, 5, 7 on each). One line per map and recorded rule set, the primes merged, the bare links folded.
test("item page: the other atlases in a few lines, about a quarter of the page's text at most", async ({ request }) => {
  const html = await (await request.get("/classical-stable/e/classical_stable_pi_61/")).text();
  const body = html.slice(html.indexOf("<body"));
  const sec = html.slice(html.indexOf("<h2>In the other atlases</h2>"), html.indexOf('<h2 id="lean">'));
  expect(extractedWords(sec) / extractedWords(body)).toBeLessThan(0.36); // 0.25 until the window of the stable atlas grew to 67, 0.27 until that of the unstable one grew to S^90, 0.31 until the seven unit maps to other spectra, folded away where nothing is recorded
  expect(sec.match(/for p = /g)?.length).toBe(3); // three lines name the primes, once each
  expect(sec).toContain(">2</a>, <a ");
  expect(sec).toMatch(/<details class="more"><summary>And \d+ links about whose map nothing is recorded<\/summary>/);
  expect(sec).toContain("π₆₂(S¹)"); // every cell is still named, as text
});

// SEO audit 2026-12-07, fix 12: a table page shows its values as the source lays them out (Toda: rows n, columns k),
// first; the list of every value with its note follows, and the Lean statements stay folded.
// Since the second round of the audit, the Lean statements are on a page of their own (<table>/lean/): Lean was 83–96 %
// of a table page's text.
test("table pages: the values as Toda's n×k table first, the Lean statements on their own page", async ({
  page,
  request,
}) => {
  const url = "/classical-unstable/t/toda_1962_unstable_tables/";
  const html = await (await request.get(url)).text();
  const at = (s) => html.indexOf(s);
  expect(at('<table class="values-matrix')).toBeGreaterThan(0);
  expect(at('<table class="values-matrix')).toBeLessThan(at("<h2>Statement</h2>"));
  expect(at("<h2>Statement</h2>")).toBeLessThan(at("Each value: note, sources, Lean"));
  expect(html).not.toContain('<div class="lean-stmt"');
  expect(html).not.toContain("theorem ");
  const lean = await (await request.get(`${url}lean/`)).text();
  expect(lean.match(/<div class="lean-stmt"/g).length).toBe(new Set(html.match(/\/lean\/#lean-[^"]+/g)).size);
  expect(lean).toContain(`href="${url}"`);
  await page.goto(url);
  const m = page.locator("table.values-matrix");
  const heads = await m.locator("thead th").allTextContents();
  expect(heads[0]).toBe("n \\ k");
  // π₁₇(S¹⁰) = ℤ/240: row n = 10, column k = 7, linked to its row in the list
  const cell = m
    .locator("tbody tr", { has: page.locator('th:text-is("10")') })
    .locator("td")
    .nth(heads.indexOf("7") - 1);
  await expect(cell).toContainText(/[ℤZ]\/240/);
  await expect(cell.locator("a")).toHaveAttribute("href", "#cell-10_17");
  await expect(page.locator("tr#cell-10_17")).toHaveCount(1);
  // the stable stems after Toda: one row, a column per stem (Konrad, 2026-12-08: rows of ten were confusing)
  await page.goto("/classical-stable/t/toda_stable_stems/");
  await expect(page.locator("table.values-matrix tbody tr")).toHaveCount(1);
  const sh = await page.locator("table.values-matrix thead th").allTextContents();
  await expect(page.locator("table.values-matrix tbody td").nth(sh.indexOf("7") - 1)).toContainText(/[ℤZ]\/240/);
});

// SEO audit 2026-12-07, second round: the landing pages of the paged atlases are the atlas's, with what it holds before
// the picker of spheres; the motivic stable atlas opens over ℂ, where its data is; the legend under a grid is folded.
test(
  "atlas landings: the atlas's heading and what it holds before the picker; motivic stable over ℂ; the legend " +
    "folded",
  async ({ browser, request, baseURL }) => {
    for (const [path, n] of [
      ["/motivic-unstable/", 91],
      ["/c2-unstable/", 34],
    ]) {
      const html = await (await request.get(path)).text();
      const at = (s) => html.indexOf(s);
      const h1 = html.slice(at("<h1"), at("</h1>"));
      expect(h1, path).toContain('class="atlas-heading"');
      expect(h1, path).not.toContain('<span class="legend">in '); // not "S^{3,2} in …": no sphere in the atlas's heading
      expect(at('<p class="lede">'), path).toBeLessThan(at('<details class="sphere-pick">'));
      expect(html.slice(at('<p class="lede">'), at('<details class="sphere-pick">')), path).toMatch(
        new RegExp(`The atlas holds [\\d,]+ .* on ${n} spheres, from \\d+ results`),
      );
      expect(at('<h2 class="sphere-heading">'), path).toBeLessThan(at('<details class="sphere-pick">'));
      expect(
        at('<details class="grid-legend"><summary>What the marks in the cells mean</summary>'),
        path,
      ).toBeGreaterThan(at('<table id="grid"'));
    }
    // a sphere's own page keeps the sphere in its heading
    const sp = await (await request.get("/motivic-unstable/s/2-1/")).text();
    const spH1 = sp.slice(sp.indexOf("<h1"), sp.indexOf("</h1>"));
    expect(spH1).toContain("Homotopy groups of");
    expect(spH1).toContain("2,1");
    expect(spH1).toContain(", motivic unstable");
    // motivic stable: over ℂ by default, hundreds of values in the grid without JavaScript
    const ctx = await browser.newContext({ baseURL, javaScriptEnabled: false });
    const page = await ctx.newPage();
    await page.goto("/motivic-stable/");
    await expect(page.locator("#grid caption")).toContainText("Groups over ℂ");
    expect(await page.locator("#grid a.cell").count()).toBeGreaterThan(500);
    await expect(page.locator("details.grid-legend")).not.toHaveAttribute("open", "");
    await ctx.close();
    const js = await browser.newContext({ baseURL });
    const p = await js.newPage();
    await p.goto("/motivic-stable/");
    await expect(p.locator('nav.lcars button[data-base="C"]')).toHaveAttribute("aria-pressed", "true");
    await p.locator('nav.lcars button[data-base="perfect_field"]').click();
    await expect(p).toHaveURL(/\/motivic-stable\/\?base=perfect_field$/);
    await js.close();
  },
);

// SEO audit 2026-12-07, second round: the answer before the controls on item pages. The heading, one sentence with the
// value, its status and its source with the locator, then badges and facts; "Add information" and "Report a mistake" after the
// mathematics. A table: one sentence, then the values, as text (a grid of links only was dropped by text extraction).
test("item pages: the answer first, the controls after the mathematics; a table's values as text", async ({
  request,
}) => {
  const html = await (await request.get("/classical-stable/e/classical_stable_pi_61/")).text();
  const at = (s) => html.indexOf(s);
  const answer = html.slice(at('<p class="answer">'), html.indexOf("</p>", at('<p class="answer">')));
  expect(at("</h1>")).toBeLessThan(at('<p class="answer">'));
  expect(at('<p class="answer">')).toBeLessThan(at('class="badge proved"'));
  expect(answer).toContain("proved. Sources: ");
  expect(answer).toContain("Wang–Xu 2017</a>, Theorem 1.9");
  expect(at("<h2>Statement</h2>")).toBeLessThan(at('<p class="actions">'));
  expect(at("<h2>In the other atlases</h2>")).toBeLessThan(at('<p class="actions">'));
  expect(at('<p class="actions">')).toBeLessThan(at('<h2 id="lean">'));
  // the bare value is gone: the answer says it
  expect(html).not.toContain('<div class="value">');
  // an open entry says so, with what is known
  const open = await (await request.get("/classical-stable/e/classical_stable_pi_60/")).text();
  expect(open.slice(open.indexOf('<p class="answer">'))).toMatch(/^<p class="answer">.*: a bound only; contains /);
  // a family and a rule: the first sentence of the statement
  const fam = await (await request.get("/classical-unstable/f/pi_i_s1_vanishing/")).text();
  expect(fam.indexOf('<p class="answer">')).toBeLessThan(fam.indexOf('class="badge proved"'));
  expect(fam.indexOf("<h2>Statement</h2>")).toBeLessThan(fam.indexOf('<p class="actions">'));
  // Toda's table: one sentence, then the values; each value is text with a small link named by its group
  const url = "/classical-unstable/t/toda_unstable_table/";
  const t = await (await request.get(url)).text();
  const ta = (s) => t.indexOf(s);
  expect(t.slice(ta('<p class="answer">'))).toMatch(
    /^<p class="answer">This table gives 75 classical unstable homotopy groups of spheres, for n from 1 to 8 and stems k from −1 to 11\. Sources: /,
  );
  expect(ta("</h1>")).toBeLessThan(ta('<p class="answer">'));
  expect(ta('<p class="answer">')).toBeLessThan(ta('<h2 id="values">'));
  expect(ta('<h2 id="values">')).toBeLessThan(ta('class="badge proved"'));
  expect(ta('<table class="values-matrix')).toBeLessThan(ta('<p class="actions">'));
  const grid = t.slice(ta('<table class="values-matrix'), t.indexOf("</table>", ta('<table class="values-matrix')));
  expect(grid).toContain('<a class="to-row" href="#cell-2_3" aria-label="π₃(S²): note, sources, Lean">↓</a>');
  // the link text is a sliver of the grid's text: no extractor drops it as a block of links
  const linkText = [...grid.matchAll(/<a\b[^>]*>([\s\S]*?)<\/a>/g)].map((m) => m[1]).join(" ");
  expect(extractedWords(linkText) / extractedWords(grid)).toBeLessThan(0.5);
});

// SEO audit 2026-12-07, second round: the Lean boilerplate once. TauCeti.lean's definitions are a glossary on /lean/,
// which item pages link; /lean/ says "proof not yet formalized" for sorry; the "proved in Lean" badge is a link.
test("Lean boilerplate: the names once on /lean/definitions/, item pages link there, the badge links the statement", async ({
  page,
  request,
}) => {
  test.skip(NO_AUDIT, NO_AUDIT_WHY);
  const lean = await (await request.get("/lean/definitions/")).text();
  expect(lean).toContain('<h2 id="glossary">What the names mean</h2>');
  for (const n of ["Sphere", "SpherePi", "StableStem", "spherePi_one_one"])
    expect(lean).toContain(`<pre id="lean-def-${n}">`);
  expect(lean).not.toContain("not proved yet (sorry)");
  expect(await (await request.get("/lean/statements/maps/")).text()).toContain("proof not yet formalized");
  const url = "/classical-stable/e/classical_stable_pi_61/";
  const html = await (await request.get(url)).text();
  expect(html).not.toContain("What the names mean:");
  expect(html).not.toContain('<pre id="lean-def-');
  expect(html).toContain('href="/lean/definitions/#glossary"');
  expect(html).toContain('<a href="/lean/definitions/#lean-def-StableStem">StableStem</a>');
  // a name defined in a second file: linked from its statement, with its file named
  const theta = await (await request.get("/classical-stable/e/classical_stable_pi_126_theta6/")).text();
  const def = "lean-def-StableStem-AdamsFiltrationAtLeast";
  expect(theta).toContain(`<a href="/lean/definitions/#${def}">StableStem.AdamsFiltrationAtLeast</a>`);
  expect(theta).toContain("AdamsFiltration.lean</code>: <a");
  expect(lean).toContain(`<pre id="${def}">`);
  // in file order: the notions of TauCeti.lean first
  const at = (n) => lean.indexOf(`<pre id="lean-def-${n}">`);
  expect(at("Sphere")).toBeLessThan(at("StableStem"));
  expect(at("StableStem")).toBeLessThan(at("IsZeroOnHomology"));
  const leanText = html.slice(html.indexOf('<h2 id="lean">'), html.indexOf("<h2>How to cite</h2>"));
  expect(extractedWords(leanText) / extractedWords(html.slice(html.indexOf("<body")))).toBeLessThan(0.15);
  // π₃(S²) = ℤ on the page of S²: proved in Lean, the badge a link to the statement on the Toda table's Lean page
  await page.goto("/classical-unstable/s/2/");
  const badge = page.locator("tr#pi-3 a.badge.lean_proved");
  await expect(badge).toHaveText("proved in Lean");
  await expect(badge).toHaveAttribute(
    "href",
    "/classical-unstable/t/toda_unstable_table/lean/#lean-toda_unstable_table-n2_i3",
  );
  await badge.click();
  await expect(page.locator("#lean-toda_unstable_table-n2_i3 .lean-proof")).toContainText("✓ proved in Lean");
});

// SEO audit 2026-12-07, fix 11: KaTeX's stylesheet as served lets formulas show in a fallback font while theirs loads.
test("KaTeX's fonts: font-display swap, never block", async ({ request }) => {
  const css = await (await request.get("/assets/katex/katex.min.css")).text();
  expect(css).toContain("@font-face");
  expect(css.match(/font-display:\s*swap/g)?.length).toBe(css.match(/@font-face/g).length);
  expect(css).not.toMatch(/font-display:\s*block/);
});

// The site ships its text font (web/assets/fonts/), so that line breaks do not depend on the reader's system: four runs of
// GitHub's checks failed on 2026-12-17 because DejaVu Sans is wider than Noto Sans.
test("the text is set in the site's own font, signs and marks too", async ({ page }) => {
  await page.goto("/classical-unstable/");
  await expect(page.locator("html")).toHaveAttribute("data-grid", "ready");
  const cdp = await page.context().newCDPSession(page);
  await cdp.send("DOM.enable");
  await cdp.send("CSS.enable");
  const { root } = await cdp.send("DOM.getDocument");
  for (const selector of ["h1", ".lede", "nav.lcars .lc-atlases", "nav.lcars a[aria-current]", "footer"]) {
    await expect
      .poll(async () => {
        const { nodeId } = await cdp.send("DOM.querySelector", { nodeId: root.nodeId, selector });
        const { fonts } = await cdp.send("CSS.getPlatformFontsForNode", { nodeId });
        return fonts.length ? fonts.filter((f) => !f.isCustomFont).map((f) => f.familyName) : ["no text"];
      }, selector)
      .toEqual([]);
  }
});

// SEO audit 2026-12-07, fix 6: the answer before the controls. At 1280×800 the grid (or /lean/'s table) starts in the
// first screen, the sentence that says what the table gives stands above the console, the filters are folded under the
// grid; on a phone /lean/'s heading is in the first screen. The stable stems are one row
// (Konrad, 2026-12-08: rows of ten were confusing).
test("answer before controls: grid in the first screen, answer above the console, filters folded, stems in one row", async ({
  browser,
  baseURL,
}) => {
  const ctx = await browser.newContext({ viewport: { width: 1280, height: 800 } });
  const page = await ctx.newPage();
  const w = watch(page, baseURL);
  const top = (sel) =>
    page
      .locator(sel)
      .first()
      .evaluate((n) => n.getBoundingClientRect().top);
  for (const path of ["/", "/classical-unstable/", "/classical-stable/"]) {
    await page.goto(path);
    await expect(page.locator("html")).toHaveAttribute("data-grid", "ready");
    expect(await top(".gridwrap"), path).toBeLessThan(FIRST_SCREEN);
    expect(await top(".lede .answer"), path).toBeLessThan(await top("nav.lcars"));
    await expect(page.locator(".lede .answer"), path).toContainText(
      /^The table below covers .*: [\d,]+ groups have a value, each with its source theorem/,
    );
    await expect(page.locator("details#filters"), path).not.toHaveAttribute("open", "");
    expect(await top("details#filters"), path).toBeGreaterThan(await top(".gridwrap"));
  }
  // /classical-stable/: one row of stems
  await expect(page.locator("#grid tbody tr")).toHaveCount(1);
  await expect(page.locator("#grid thead th").nth(2)).toHaveText("0");
  await page.locator("details#filters > summary").click();
  await expect(page.locator("form#controls")).toBeVisible();
  await page.goto("/lean/");
  expect(await top("main table")).toBeLessThan(FIRST_SCREEN);
  expect(w.errors).toEqual([]);
  await ctx.close();
  const phone = await browser.newContext({ viewport: { width: 390, height: 844 } });
  const p = await phone.newPage();
  await p.goto("/lean/");
  await expect(p.locator("main h1")).toBeInViewport();
  // the subnavigation: one line per row, scrolled sideways
  for (const h of await p
    .locator("nav.subnav .lc-row")
    .evaluateAll((ns) => ns.map((n) => n.getBoundingClientRect().height)))
    expect(h).toBeLessThan(45);
  await phone.close();
});

test("raster icons: the apple-touch icon linked from every page, served as a 180 px PNG", async ({ request }) => {
  const html = await (await request.get("/")).text();
  expect(html).toContain('<link rel="apple-touch-icon" href="/assets/apple-touch-icon.png">');
  const png = await request.get("/assets/apple-touch-icon.png");
  expect(png.status()).toBe(200);
  const b = await png.body();
  expect(b.subarray(1, 4).toString()).toBe("PNG");
  expect([b.readUInt32BE(16), b.readUInt32BE(20)]).toEqual([180, 180]);
  for (const f of ["icon-512.png", "logo-1024.png"]) expect((await request.get(`/assets/${f}`)).status()).toBe(200);
});

test("sphere pages tell the story of the sphere and link the other atlases (S^1, S^7)", async ({ request }) => {
  const s7 = await (await request.get("/classical-unstable/s/7/")).text();
  expect(s7).toContain('id="about-sphere"');
  expect(s7).toContain("the unit octonions");
  expect(s7).toContain('id="other-atlases"');
  expect(s7).toContain('href="/motivic-unstable/s/7-4/"');
  expect(s7).toContain('href="/c2-unstable/s/7-4/"');
  expect(s7).toContain('href="/classical-stable/"');
  const s1 = await (await request.get("/classical-unstable/s/1/")).text();
  expect(s1).toContain("the unit real numbers"); // S^0 has no page: its story is on the first sphere's
  expect(s1).toContain("the unit complex numbers");
  const s2 = await (await request.get("/classical-unstable/s/2/")).text();
  expect(s2).toContain("the complex projective line");
  expect(await (await request.get("/classical-unstable/s/4/")).text()).toContain("the quaternionic projective line");
  expect(await (await request.get("/classical-unstable/s/8/")).text()).toContain("the octonionic projective line");
  const s5 = await (await request.get("/classical-unstable/s/5/")).text();
  expect(s5).not.toContain('id="about-sphere"');
});

test("tables: no column of short words is squeezed, at desktop and phone width", async ({ browser }) => {
  for (const width of [1280, 390]) {
    const ctx = await browser.newContext({ viewport: { width, height: 800 } });
    const page = await ctx.newPage();
    for (const p of [
      "/open/classical-unstable/",
      "/classical-unstable/s/10/",
      "/classical-unstable/f/serre_rational_unstable_zero/",
      "/maps/",
      "/tables/",
      "/classical-unstable/t/toda_1962_unstable_tables/",
    ]) {
      await page.goto(p);
      const bad = await page.evaluate(() =>
        [...document.querySelectorAll(".tablewrap td, .tablewrap th")]
          .filter((c) => {
            const text = c.textContent.trim();
            if (!text || text.length > 20 || c.querySelector("br, sub, sup, details, .badge, .katex")) return false;
            const r = document.createRange();
            r.selectNodeContents(c);
            return r.getBoundingClientRect().height > 2.6 * parseFloat(getComputedStyle(c).lineHeight);
          })
          .map((c) => c.textContent.trim()),
      );
      expect([p, width, bad.slice(0, 3)]).toEqual([p, width, []]);
      // the page itself never scrolls sideways; on a wide screen neither do tables of text
      expect([p, await page.evaluate(() => document.documentElement.scrollWidth)]).toEqual([p, width]);
      if (width === 1280)
        expect([
          p,
          await page.evaluate(
            () =>
              [...document.querySelectorAll(".tablewrap")].filter(
                (w) => !w.querySelector(".values-matrix") && w.scrollWidth > w.clientWidth + 1,
              ).length,
          ),
        ]).toEqual([p, 0]);
    }
    await ctx.close();
  }
});

// The signs of the atlases, the rails and the board (SPEC §13.30).
test("the board: atlases where the maps put them, at every width, and rails that say stable or unstable", async ({
  page,
}) => {
  const at = (id) =>
    page.locator(`.board a[data-atlas="${id}"]`).evaluate((a) => {
      const r = a.getBoundingClientRect();
      return [r.left, r.top];
    });
  await page.setViewportSize({ width: 1280, height: 900 });
  await page.goto("/motivic-unstable/");
  let [mu, cu, ms, cs] = [
    await at("motivic_unstable"),
    await at("classical_unstable"),
    await at("motivic_stable"),
    await at("classical_stable"),
  ];
  expect(mu[0]).toBeLessThan(cu[0]);
  expect(Math.abs(mu[1] - cu[1])).toBeLessThan(2);
  expect(mu[1]).toBeLessThan(ms[1]);
  expect(Math.abs(cu[0] - cs[0])).toBeLessThan(2);
  await expect(page.locator(".frame .rails i")).toHaveCount(3);
  await expect(page.locator(".frame")).toHaveAttribute("data-kind", "unstable");
  expect(await page.locator(".rails").evaluate((r) => getComputedStyle(r).maskImage)).toContain(
    "repeating-linear-gradient",
  );
  for (const w of [1280, 1190, 1024, 768, 660, 390]) {
    await page.setViewportSize({ width: w, height: 900 });
    await page.goto("/motivic-unstable/");
    if (w < 640) await page.locator("[data-lc-toggle]").click();
    const fit = await page
      .locator(".board")
      .evaluate((b) => [b.scrollWidth - b.clientWidth, document.documentElement.scrollWidth - innerWidth]);
    expect(Math.max(...fit), `width ${w}`).toBeLessThanOrEqual(1);
  }
  // turned on the phone: theories downwards, stable to the right
  [mu, cu, ms] = [await at("motivic_unstable"), await at("classical_unstable"), await at("motivic_stable")];
  expect(mu[1]).toBeLessThan(cu[1]);
  expect(mu[0]).toBeLessThan(ms[0]);
  // the open drawer covers no atlas and moves nothing down
  await page.setViewportSize({ width: 1280, height: 900 });
  await page.goto("/motivic-unstable/");
  const gridTop = () => page.locator("#grid").evaluate((g) => Math.round(g.getBoundingClientRect().top + scrollY));
  const before = await gridTop();
  await page.locator("#grid button.cell").first().click();
  await expect(page.locator("#drawer")).toBeVisible();
  const [end, drawer] = await page.evaluate(() => [
    Math.max(...[...document.querySelectorAll(".board > a")].map((a) => a.getBoundingClientRect().right)),
    document.querySelector("#drawer").getBoundingClientRect().left,
  ]);
  expect(end).toBeLessThanOrEqual(drawer);
  expect(Math.abs((await gridTop()) - before)).toBeLessThanOrEqual(2);
  await page.goto("/classical-stable/");
  await expect(page.locator(".frame .rails i")).toHaveCount(1);
  expect(await page.locator(".rails").evaluate((r) => getComputedStyle(r).maskImage)).toBe("none");
});

test("every sign on a page has its drawing", async ({ page }) => {
  for (const path of ["/", "/maps/", "/conventions/", "/open/", "/lean/", "/tables/", "/classical-unstable/s/10/"]) {
    await page.goto(path);
    const [n, missing] = await page.evaluate(() => {
      const u = [...document.querySelectorAll("svg.sg use")];
      return [u.length, u.filter((x) => !document.querySelector(x.getAttribute("href"))).length];
    });
    expect(n, path).toBeGreaterThan(0);
    expect(missing, path).toBe(0);
  }
});

// Long lists as lines that open, with the sections beside them (SPEC §13.31).
for (const area of ["ext", "open", "lean", "tools", "techniques", "notes", "corrections", "refs", "contribute", "about"])
  test(`backdrop of /${area}/: beside the introduction, never under it, not on a phone or on paper`, async ({
    page,
    baseURL,
  }) => {
    await page.setViewportSize({ width: 1280, height: 800 });
    await page.goto(`${baseURL}/${area}/`);
    const drawing = page.locator(".backdrop");
    await expect(drawing).toHaveCount(1);
    const file = await page.request.get(`${baseURL}/assets/areas/${area}.svg`);
    expect(file.headers()["content-type"]).toContain("svg");
    for (const width of [1024, 1280, 1720, 2560]) {
      await page.setViewportSize({ width, height: 800 });
      const box = await drawing.boundingBox();
      if (width >= 1280) expect(box, `${area} at ${width}`).not.toBeNull();
      if (!box) continue; // no room beside the text
      // every paragraph between the heading and the first section that begins beside the drawing
      const end = await page.evaluate(() => {
        const intro = [];
        for (let e = document.querySelector("main h1").nextElementSibling; e && !e.matches("h2, section"); e = e.nextElementSibling)
          intro.push(...(e.matches("p") ? [e] : e.querySelectorAll("p")));
        const bottom = document.querySelector(".backdrop").getBoundingClientRect().bottom;
        const boxes = intro.map((p) => p.getBoundingClientRect()).filter((p) => p.top < bottom);
        return Math.max(...boxes.map((p) => p.right));
      });
      expect(end).toBeGreaterThan(0);
      expect(box.x, `${area} at ${width}`).toBeGreaterThanOrEqual(end - 1);
      expect(box.width, `${area} at ${width}`).toBeGreaterThan(200);
      expect(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth)).toBe(true);
    }
    await page.setViewportSize({ width: 375, height: 700 });
    await expect(drawing).toBeHidden();
    await page.setViewportSize({ width: 1280, height: 800 });
    await page.emulateMedia({ media: "print" });
    await expect(drawing).toBeHidden();
  });

test("no backdrop on / and /maps/, whose heads are full", async ({ page, baseURL }) => {
  for (const path of ["/", "/maps/"]) {
    await page.goto(baseURL + path);
    await expect(page.locator(".backdrop")).toHaveCount(0);
  }
});

test("folded pages: short, every line opens by its address, Open all, the section in view marked", async ({
  page,
  baseURL,
}) => {
  const w = watch(page, baseURL);
  await page.setViewportSize({ width: 1280, height: 800 });
  // Measured by the entry, since both lists grow (2026-12-26: the Corrections passed a fixed limit of 10 screens).
  for (const path of ["/corrections/", "/refs/"]) {
    await page.goto(path);
    const { height, entries } = await page.evaluate(() => ({
      height: document.documentElement.scrollHeight - 2 * innerHeight,
      entries: document.querySelectorAll("main tbody tr, main li[id], main .row").length,
    }));
    expect(entries, path).toBeGreaterThan(50);
    expect(height / entries, `${path}: pixels for each entry`).toBeLessThan(80);
  }
  // a map with many rules: each a line that opens
  await page.goto("/maps/c2_stable_realization/");
  const rows = page.locator(".row");
  // the title of a line is a heading of the page's outline, with the button that opens it inside (accessibility, accordion)
  const first = rows.first();
  const button = first.getByRole("heading").first().getByRole("button");
  await expect(button).toHaveAttribute("aria-expanded", "false");
  await expect(first.locator("> .in")).toBeHidden();
  await button.press("Enter");
  await expect(button).toHaveAttribute("aria-expanded", "true");
  await expect(first.locator("> .in")).toBeVisible();
  await first.locator("> .row-head").click({ position: { x: 5, y: 12 } });
  await expect(button).toHaveAttribute("aria-expanded", "false");
  const n = await rows.count();
  expect(n).toBeGreaterThan(3);
  await expect(page.locator(".row.open")).toHaveCount(0);
  await expect(page.locator(".row-head a, details.row")).toHaveCount(0); // a click on a line always opens it
  expect(
    await rows.evaluateAll((ds) => ds.filter((d) => !d.children[1].id || !d.children[1].textContent.trim()).length),
  ).toBe(0);
  await page.getByRole("button", { name: "Open all" }).click();
  await expect(page.locator(".row.open")).toHaveCount(n);
  await page.getByRole("button", { name: "Close all" }).click();
  await expect(page.locator(".row.open")).toHaveCount(0);
  // the list of sections stays beside the page and marks where one is
  await page.goto("/maps/#maps-realization");
  const sub = page.locator("main.sided > nav.side");
  await expect(sub).toBeInViewport();
  await expect(sub.locator('[aria-current="true"]')).toHaveCount(1);
  await expect(sub.locator('[aria-current="true"]')).toHaveAttribute("href", "#maps-realization");
  // an Ext page has the stems of its long table there too: the stem in view is marked, and its section
  await page.goto("/ext/motivic-c/#stem-30");
  await expect(sub.locator('[aria-current="true"]')).toHaveCount(2);
  await expect(sub.locator('.jumps [aria-current="true"]')).toHaveAttribute("href", "#stem-30");
  await expect(sub.locator('.lc-row:not(.jumps) [aria-current="true"]')).toHaveAttribute("href", "#stems");
  expect(w.foreign).toEqual([]);
  expect(w.errors).toEqual([]);
});

// A page per note and per map (SPEC §13.50): the list keeps a line with the old address, a rule's old address arrives on its map's page.
test("notes and maps: a page each, linked from a line; old addresses arrive", async ({ page, baseURL }) => {
  const w = watch(page, baseURL);
  await page.setViewportSize({ width: 1280, height: 800 });
  for (const [path, line, most] of [
    ["/notes/", (id) => id, 10],
    ["/maps/", (id) => `map-${id}`, 11],
  ]) {
    await page.goto(path);
    expect(await page.evaluate(() => document.documentElement.scrollHeight / innerHeight), path).toBeLessThan(most);
    const lines = await page
      .locator("ul.item-lines > li")
      .evaluateAll((ls) => ls.map((l) => [l.id, l.querySelector("a").getAttribute("href")]));
    expect(lines.length, path).toBeGreaterThan(20);
    for (const [id, href] of lines) expect(id).toBe(line(href.split("/")[2]));
  }
  await page.goto("/notes/#stem_1_spin");
  await expect(page.locator("#stem_1_spin")).toBeInViewport();
  await page.locator("#stem_1_spin > a").click();
  await expect(page.locator("h1")).toContainText("Stem 1");
  await expect(page.locator("#sources + ol.cites li").first()).toBeVisible();
  await page.goto("/maps/#map-stab_classical");
  await expect(page.locator("#map-stab_classical")).toBeInViewport();
  await page.locator("#map-stab_classical > a").click();
  await expect(page).toHaveURL(/\/maps\/stab_classical\/$/);
  await expect(page.locator(".map-example")).toHaveCount(1);
  await expect(page.locator(".row > #rule-freudenthal_edge")).toHaveCount(1);
  for (const [id, map] of [
    ["rule-heller_ormsby_iso", "c2_stable_realization"],
    ["rules-stab_su", "stab_su"],
  ]) {
    await page.goto("about:blank");
    await page.goto(`/maps/#${id}`);
    await expect(page).toHaveURL(new RegExp(`/maps/${map}/#${id}$`));
    await expect(page.locator(`#${id}`)).toBeInViewport();
  }
  expect(w.errors).toEqual([]);
});

test("light or dark: the header's button switches, remembers, and follows the system again (Konrad, 2026-12-16)", async ({
  browser,
  baseURL,
}) => {
  const ctx = await browser.newContext({ colorScheme: "dark", baseURL });
  const page = await ctx.newPage();
  const w = watch(page, baseURL);
  const bg = () => page.evaluate(() => getComputedStyle(document.body).backgroundColor);
  const kept = () => page.evaluate(() => localStorage.getItem("spheres-theme"));
  await page.goto("/");
  const dark = await bg();
  const button = page.locator("header.site button.theme");
  await expect(button).toHaveAccessibleName("Switch to light mode");
  expect(await kept()).toBeNull();
  await button.click();
  await expect(button).toHaveAccessibleName("Switch to dark mode");
  expect(await bg()).toBe("rgb(255, 255, 255)");
  await page.goto("/lean/"); // on every page, from the first paint
  expect(await bg()).toBe("rgb(255, 255, 255)");
  await button.click(); // the system's own: nothing is kept
  expect(await bg()).toBe(dark);
  expect(await kept()).toBeNull();
  await page.emulateMedia({ colorScheme: "light" });
  await expect(button).toHaveAccessibleName("Switch to dark mode");
  await button.click();
  expect(await bg()).toBe(dark);
  await page.emulateMedia({ colorScheme: "light", media: "print" }); // paper stays light
  expect(await bg()).toBe("rgb(255, 255, 255)");
  expect(w.errors).toEqual([]);
  await ctx.close();
});

test("progress: a bar per atlas, every group on demand, and what stands under the pointer", async ({
  page,
  baseURL,
  browser,
}) => {
  const w = watch(page, baseURL);
  await page.goto("/progress/");
  const { list } = await (await page.request.get("/data/progress.json")).json();
  await expect(page.locator(".pg-bar")).toHaveCount(list.length);
  const tip = page.locator("#pg-tip");
  await page.locator("#classical_stable .pg-bar").hover({ position: { x: 1, y: 10 } });
  await expect(tip).toHaveText("π0sproved in Lean");
  const squares = page.locator("#classical_su .pg-squares");
  await expect(squares).toBeHidden();
  await page.locator("#classical_su summary").click();
  await squares.hover({ position: { x: 2, y: 2 } });
  await expect(tip).toHaveText("π3(SU(2))proved in Lean");
  await page.mouse.move(2, 2);
  await expect(tip).toBeHidden();
  for (const path of ["/", "/news/"]) {
    await page.goto(path);
    await expect(page.locator('main a[href="/progress/"]').last()).toBeVisible();
  }
  await expect(page.locator(".lean-graph svg")).toBeVisible();
  expect(w.foreign).toEqual([]);
  expect(w.errors).toEqual([]);
  // without JavaScript the squares open too, and the page never gets wider than a phone
  const ctx = await browser.newContext({ javaScriptEnabled: false, viewport: { width: 375, height: 800 }, baseURL });
  const plain = await ctx.newPage();
  await plain.goto("/progress/");
  await plain.locator("#classical_su summary").click();
  await expect(plain.locator("#classical_su .pg-squares")).toBeVisible();
  expect(await plain.evaluate(() => document.documentElement.scrollWidth)).toBe(375);
  await ctx.close();
});

test("the console's buttons share one rounding, the atlases' plates too (Konrad, 2026-12-16)", async ({ page }) => {
  await page.goto("/");
  const radii = await page
    .locator("nav.lcars .lc:visible")
    .evaluateAll((bs) => [...new Set(bs.map((b) => getComputedStyle(b).borderRadius))]);
  expect(radii).toEqual(["9.6px"]);
});

test(
  "the frame: elbow and bar at every width, groups of pages, a foot with four things, panels in the theory's " +
    "colour (Konrad, 2026-12-16)",
  async ({ page, baseURL }) => {
    const w = watch(page, baseURL);
    for (const width of [1280, 1100, 768, 390]) {
      await page.setViewportSize({ width, height: 800 });
      await page.goto("/about/");
      const [brand, bar, nav, over] = await page.evaluate(() => [
        ...[".brand", ".bar", "nav"].map((s) =>
          document.querySelector(`header.site ${s}`).getBoundingClientRect().toJSON(),
        ),
        document.documentElement.scrollWidth - innerWidth,
      ]);
      expect(over, `width ${width}`).toBeLessThanOrEqual(0);
      expect(Math.abs(bar.left - brand.right), `width ${width}`).toBeLessThan(1); // the block runs into the bar
      expect(Math.abs(bar.bottom - brand.bottom), `width ${width}`).toBeLessThan(1);
      if (width === 1280)
        expect(nav.height).toBeLessThan(45); // the menu on one line
      else expect(nav.top).toBeGreaterThanOrEqual(bar.bottom - 1);
    }
    await page.setViewportSize({ width: 1280, height: 800 });
    const main = page.locator('nav[aria-label="Main"] a[aria-current="page"]');
    for (const [path, entry, name] of [
      ["/tables/", "References", "Source tables"],
      ["/ext/motivic-c/", "Ext", "Over ℂ"],
      ["/tools/", "Tools", "Our tools"],
      ["/tools/others/", "Tools", "Other tools"],
      ["/refs/", "References", "References"],
      ["/conventions/", "About", "Conventions"],
      ["/data/", "About", "Data"],
      ["/progress/", "About", "Progress"],
      ["/news/", "About", "What's new"],
    ]) {
      await page.goto(path);
      await expect(main, path).toHaveText(entry);
      await expect(page.locator('main nav.subnav [aria-current="page"]'), path).toHaveText(name);
    }
    expect(
      await page.locator("footer a:not(.commit, .source)").evaluateAll((as) => as.map((a) => a.textContent).slice(1)),
    ).toEqual(["CC BY 4.0", "Apache 2.0", "Impressum", "Privacy"]);
    const edge = async (path) => {
      await page.goto(path);
      return page.locator("main > p.answer").evaluate((p) => getComputedStyle(p).borderLeftColor);
    };
    expect(await edge("/classical-unstable/f/serre_rational_unstable_zero/")).not.toBe(
      await edge("/motivic-stable/f/rso_first_stem/"),
    );
    await page.emulateMedia({ media: "print" });
    expect(await page.locator("main > p.answer").evaluate((p) => getComputedStyle(p).borderLeftWidth)).toBe("0px");
    expect(w.errors).toEqual([]);
  },
);

test("a cell without a value is framed too when it is selected", async ({ page }) => {
  await page.goto("/classical-stable/");
  await page.waitForFunction(() => document.documentElement.dataset.grid === "ready");
  await page.evaluate(() => document.querySelector("#grid td.empty button").click());
  await expect(page.locator("#grid td.selected.empty")).toHaveCount(1);
  await expect(page.locator("#drawer")).toBeVisible();
});

test("the head names every module the page loads, so that none waits for another", async ({ page }) => {
  const loaded = [];
  page.on("response", (r) => {
    const { pathname } = new URL(r.url());
    if (pathname.endsWith(".js")) loaded.push(pathname);
  });
  await page.goto("/classical-stable/");
  await page.waitForFunction(() => document.documentElement.dataset.grid === "ready");
  const named = await page.$$eval("head link[rel=modulepreload], script[src]", (es) =>
    es.map((e) => e.getAttribute("href") ?? e.getAttribute("src")),
  );
  expect(loaded.filter((f) => !named.includes(f))).toEqual([]);
  expect(new Set(loaded).size).toBe(loaded.length); // each once
});

test("a submission that names no item, but a word JavaScript knows, hides no other", async ({ page }) => {
  const words = ["constructor", "__proto__", "toString"];
  const row = { status: "pending", created: "2026-12-16T12:00:00Z", description: "x" };
  const rows = words.map((word, i) => ({ ...row, id: i + 1, item: word, atlas: word, base: word }));
  await page.route("**/api/submissions", (route) => route.fulfill({ json: rows }));
  await page.goto("/submissions/");
  const listed = page.locator("ol.submissions > li");
  await expect(listed).toHaveCount(words.length);
  for (const [i, word] of words.entries())
    await expect(listed.nth(i).locator("dt:text-is('Starting from') + dd")).toHaveText(word);
  await page.goto("/contribute/?atlas=classical_unstable&item=constructor");
  await expect(page.locator("#keys-hint")).not.toBeEmpty();
  await expect(page.locator("#started-from")).toBeHidden();
});

test("the form accepts the stable column it was opened from (n=inf), and still refuses what is no index", async ({ page }) => {
  await page.goto("/su/#cell=inf_3");
  await page.locator("#drawer a", { hasText: "Add information" }).click();
  await expect(page).toHaveURL(/\/contribute\/\?/);
  const target = page.locator("#f-target");
  await expect(target).toHaveValue("n=inf");
  const valid = () => target.evaluate((field) => field.checkValidity());
  expect(await valid()).toBe(true);
  for (const [value, ok] of [["n = inf", true], ["p=3,q=2", true], ["n=-1", true], ["k=inf", false], ["n=infinite", false]]) {
    await target.fill(value);
    expect([value, await valid()]).toEqual([value, ok]);
  }
});

test("an accepted submission links what it became: an effort, a tool, a problem, a reference", async ({ page, request }) => {
  const atlas = await (await request.get("/atlas.json")).json();
  const effort = atlas.efforts.find((ef) => ef.kind !== "tool");
  const tool = atlas.efforts.find((ef) => ef.kind === "tool");
  const settled = (p) => ["proved", "refuted"].includes(p.status);
  const openProblem = atlas.problems.find((p) => !settled(p));
  const solved = atlas.problems.find(settled);
  const became = [
    ["efforts", effort.id, `/lean/elsewhere/#effort-${effort.id}`],
    ["efforts", tool.id, `/tools/others/#effort-${tool.id}`],
    ["problems", openProblem.id, `/open/#problem-${openProblem.id}`],
    ["problems", solved.id, `/open/solved/#problem-${solved.id}`],
    ["references", atlas.references[0].id, `/refs/#ref-${atlas.references[0].id}`],
  ];
  const row = { id: 1, status: "published", created: "2026-12-16T12:00:00Z", description: "x" };
  const applied = became.map(([collection, id]) => ["add", collection, id]);
  await page.route("**/api/submissions", (route) => route.fulfill({ json: [{ ...row, applied }] }));
  await page.goto("/submissions/");
  const links = page.locator("ol.submissions dt:text-is('Became') + dd a");
  await expect(links).toHaveCount(became.length);
  for (const [i, [, id, url]] of became.entries()) {
    await expect(links.nth(i)).toHaveAttribute("href", url);
    await expect(links.nth(i)).not.toHaveText(id);
    const [path, anchor] = url.split("#");
    expect(await (await request.get(path)).text()).toContain(`id="${anchor}"`);
  }
});

test("the address of a table that another replaced leads there, with the cell (SPEC §13.50)", async ({ page, baseURL }) => {
  const w = watch(page, baseURL);
  for (const [old, now, cell] of [
    ["thomeier_near_stable_orders_38_87", "near_stable_groups_stems_35_87", ""],
    ["toda_2003_3_primary_orders_58_78", "toda_2003_3_primary_stems_58_79", "#cell-11_73"],
    ["toda_2003_3_primary_orders_58_78", "toda_2003_3_primary_stems_58_79", "lean/"],
  ]) {
    await page.goto(`/classical-unstable/t/${old}/${cell}`);
    await expect(page).toHaveURL(`${baseURL}/classical-unstable/t/${now}/${cell}`);
    if (cell.startsWith("#")) await expect(page.locator(cell)).toBeInViewport();
  }
  expect(w.foreign).toEqual([]);
  expect(w.errors).toEqual([]);
});

test("references, open groups and running times on pages of their own; the old addresses arrive (SPEC §13.50)", async ({
  page,
  baseURL,
}) => {
  const w = watch(page, baseURL);
  // /refs/: a line per work, with the anchor every citation links and a link to the work's page
  await page.goto("/refs/#ref-Toda1962");
  const line = page.locator("#reflist > li#ref-Toda1962");
  await expect(line).toBeInViewport();
  await expect(line).toContainText(/Toda.*1962.*cited by \d+/);
  await expect(page.locator("#reflist details")).toHaveCount(0);
  const n = await page.locator("#reflist > li").count();
  await expect(page.locator('#reflist > li > a[href^="/refs/"]')).toHaveCount(n);
  await line.locator('a[href="/refs/Toda1962/"]').click();
  await expect(page.locator("h1")).toContainText("Composition Methods");
  const cited = Number((await page.locator("#cited-by").textContent()).match(/\d+/)[0]);
  expect(cited).toBeGreaterThan(5);
  await expect(page.locator("#cited-by + ul > li")).toHaveCount(cited);
  await expect(page.locator('main a[href="/refs/#ref-Toda1962"]')).toHaveCount(1);
  // /open/: the count per atlas, the statements on /open/groups/
  await page.goto("/open/#undetermined");
  await expect(page.locator("#undetermined")).toBeInViewport();
  const rows = page.locator("#undetermined + p + ul > li");
  let groups = 0;
  for (const text of await rows.allTextContents()) groups += Number(text.match(/(\d+) statements?$/)[1]);
  await rows.first().locator("a").click();
  await expect(page).toHaveURL(/\/open\/groups\/#groups-/);
  await expect(page.locator("main > h2 + ul > li")).toHaveCount(groups);
  // /tools/: the anchors that moved, #speedup named in the README of cmot
  for (const id of ["speedup", "cost", "novikov-cost"]) {
    await page.goto("/");
    await page.goto(`/tools/#${id}`);
    await expect(page).toHaveURL(new RegExp(`/tools/speed/#${id}$`));
    await expect(page.locator(`h2#${id}`)).toBeInViewport();
  }
  await page.goto("/tools/");
  await expect(page).toHaveURL(/\/tools\/$/);
  await expect(page.locator("main path.line, main table")).toHaveCount(0);
  await expect(page.locator('main a[href="/tools/speed/"]')).toHaveCount(1);
  expect(w.errors).toEqual([]);
});

test("a recent preprint whose proofs were not checked is named under the answer and marked on /refs/", async ({
  request,
}) => {
  const line = "is a recent preprint; its proofs were not checked here.";
  const html = async (p) => (await request.get(p)).text();
  expect(await html("/motivic-unstable/f/pi1_s1_gm_odd/")).toContain(line);
  expect(await html("/motivic-unstable/e/pi_2_0_of_s_3_2/")).toContain(line);
  expect(await html("/exceptional/t/g2_degree_25/")).not.toContain(line);
  expect(await html("/refs/")).toContain("recent preprint, proofs not checked here");
  expect(await html("/maps/complex_unstable/")).toContain(line);
});

test("the spectra: a row for each under a heading of their own, the unit map in the drawer, not counted with the spheres", async ({
  page,
  baseURL,
}) => {
  const w = watch(page, baseURL);
  await page.goto("/classical-spectra/#cell=3_20");
  await expect(page.locator("h1")).toHaveText("Table of homotopy groups of the classical spectra");
  const row = page.locator(".lc-row", { hasText: "Spectra" });
  await expect(row.locator('a[data-atlas="classical_spectra"]')).toHaveAttribute("aria-current", "page");
  await expect(page.locator("#grid th[scope=row]").filter({ hasText: /^(ko|ku|tmf)$/ })).toHaveCount(3);
  await expect(page.locator("#drawer")).toContainText("Unit map to tmf");
  await expect(page.locator("#drawer")).toContainText("From tmf to ko");
  // the K(1)-local sphere: a row per prime, and a complete group without the mark of a completion
  await expect(page.locator("#grid th[scope=row]").filter({ hasText: /^K\(1\), p=[2357]$/ })).toHaveCount(4);
  await page.goto("/classical-spectra/#cell=102_-1");
  await expect(page.locator("#drawer")).toContainText("spaces (integral)");
  // the table of the 2-completed groups: one row, the spectrum
  await page.goto("/classical-spectra/t/tmf_two_primary/");
  await expect(page.locator("table.values-matrix tbody th")).toHaveText("tmf");
  await page.goto("/maps/unit_tmf/");
  await expect(page.locator("main")).toContainText("Classical spectra");
  expect(w.foreign).toEqual([]);
  expect(w.errors).toEqual([]);
});

test("the exceptional groups: rows headed by the groups' names, tables laid out by group and degree", async ({
  page,
}) => {
  await page.goto("/exceptional/#cell=4_23");
  await page.waitForSelector("html[data-grid=ready]");
  await expect(page.locator("#grid")).toContainText("F₄");
  await expect(page.locator("#grid")).toContainText("G₂");
  const drawer = page.locator("#drawer");
  await expect(drawer).toContainText("i = 23, n = 4");
  await expect(drawer).not.toContainText("group = ");
  await page.goto("/exceptional/t/mimura_1967_exceptional/");
  const rows = page.locator("table.values-matrix tbody th[scope=row]");
  await expect(rows).toHaveText(["G₂", "F₄"]);
  await page.goto("/so/t/kachi_mukai_2000_so/");
  await expect(rows.first()).toHaveText("SO(10)");
});

test("a copied formula pastes as TeX; the drawer leads down to its notes", async ({
  page,
  baseURL,
}) => {
  const w = watch(page, baseURL);
  await page.goto("/classical-stable/t/toda_stable_stems/");
  const copied = await page.evaluate(() => {
    const row = document.getElementById("cell-_.3");
    const range = document.createRange();
    range.selectNode(row);
    getSelection().removeAllRanges();
    getSelection().addRange(range);
    const dt = new DataTransfer();
    document.dispatchEvent(new ClipboardEvent("copy", { clipboardData: dt, bubbles: true, cancelable: true }));
    return dt.getData("text/plain");
  });
  expect(copied).toContain("$\\mathbb{Z}/24$");
  await page.goto("/classical-stable/#cell=_.3");
  const d = page.locator("#drawer");
  const jump = d.locator("dd a", { hasText: /notes? below ↓$/ });
  await expect(jump).toContainText("Why this number?");
  await jump.click();
  await expect(page).toHaveURL(/#cell=_\.3$/); // the address keeps the cell
  await expect(d.locator(".notes-by")).toHaveText("Notes written by Claude from the cited passages.");
  await expect(d.locator(".notes-by")).toBeInViewport();
  expect(w.errors).toEqual([]);
});

test("an address of a cell the table does not have says so; a click clears it", async ({ page, baseURL }) => {
  const w = watch(page, baseURL);
  await page.goto("/classical-unstable/#cell=999_1");
  await expect(page.locator(".no-cell")).toContainText("There is no cell “999_1” in this table. It covers");
  await page.locator('#grid button.cell[aria-label^="i = 4, n = 3:"]').click();
  await expect(page.locator(".no-cell")).toHaveCount(0);
  await page.goto("/classical-stable/#cell=_.3");
  await expect(page.locator("#drawer")).toBeVisible();
  await expect(page.locator(".no-cell")).toHaveCount(0);
  expect(w.errors).toEqual([]);
});

test("the counts of the classical unstable atlas agree on the home page and on its own (SPEC §13.43)", async ({
  page,
}) => {
  const num = (re, s) => Number((re.exec(s)?.[1] ?? "0").replace(/,/g, ""));
  await page.goto("/");
  const card = await page
    .locator('.card:has(h3 a[href="/classical-unstable/"]) .legend', { hasText: "cells with a value" })
    .textContent();
  await page.goto("/classical-unstable/");
  const answer = await page.locator(".answer").first().textContent();
  const box = await page.locator("[data-complete] span:not([hidden])").textContent();
  expect(num(/([\d,]+) cells with a value/, card)).toBe(num(/: ([\d,]+) groups have a value/, answer));
  expect(num(/([\d,]+) only rationally/, card)).toBe(num(/([\d,]+) known only rationally/, answer));
  expect(num(/([\d,]+) open/, card)).toBe(num(/([\d,]+) are open/, answer));
  const part = num(/([\d,]+) more known in part/, card);
  expect(part).toBe(num(/([\d,]+) more are known only in part/, answer));
  expect(part).toBe(num(/(\d+) with only a part/, box));
});

test("pages claim no more than the data (SPEC §13.43)", async ({ page }) => {
  const description = () => page.locator('meta[name="description"]').getAttribute("content");
  // a proved theorem about an open group is not announced as "Open: …"
  await page.goto("/classical-stable/e/classical_stable_pi_126_theta6/");
  expect(await description()).toMatch(/^Partly known: /);
  // the count is of whole integral values, the same as the page's own
  await page.goto("/classical-unstable/");
  const whole = /^([\d,]+) .* with a value and [\d,]+ known in part/.exec(await description())?.[1].replace(",", "");
  expect(Number(whole)).toBeGreaterThan(0);
  await expect(page.locator("[data-complete] span:not([hidden])")).toContainText(
    `${whole} cells with an integral value`,
  );
  // no source states these values: concluded here, not "proved in the literature"
  for (const path of ["/exceptional/t/f4_degree_23/", "/c2-stable/e/c2_stable_pi_15_8/"]) {
    await page.goto(path);
    await expect(page.locator("main .badge.own").first()).toHaveText("concluded here");
    await expect(page.locator("main .badge.proved")).toHaveCount(0);
  }
  await page.goto("/classical-unstable/t/integral_unstable_stems_23_24/");
  await expect(page.locator("main .answer")).toContainText("concluded here from the sources cited");
  // in the grid, the drawer, the filter and on the stem's page too
  await page.goto("/classical-stable/#cell=_.84");
  const cell = page.locator('#grid button.cell[aria-label^="k = 84"]');
  await expect(cell.locator(".glyph")).toHaveText("∴");
  await expect(cell).toHaveAttribute("aria-label", /concluded here/);
  await expect(page.locator("#drawer")).toContainText("concluded here from the sources cited");
  await page.goto("/classical-stable/?status=own");
  await expect(page.locator("#grid .cell.own.filtered")).toHaveCount(0);
  await expect(page.locator('#grid .cell[data-status="proved"]:not(.own):not(.filtered)')).toHaveCount(0);
  expect(await page.locator("#grid .cell.own").count()).toBeGreaterThan(0);
  await page.goto("/corrections/");
  await expect(page.locator(".badge.e-by-atlas").first()).toHaveText("concluded here");
});

test("the Ext pages: a class of the chart leads to its line, τ = 1 to the other page, a stem to its classes", async ({
  page,
  baseURL,
}) => {
  const w = watch(page, baseURL);
  await page.goto("/ext/classical/");
  await page.locator('svg.ext-chart a[href="#c-14-4"]').click();
  await expect(page).toHaveURL(/#c-14-4$/);
  await expect(page.locator("#c-14-4")).toBeInViewport();
  await expect(page.locator("#c-14-4 b")).toHaveText("d₀");
  await page.locator("#c-14-4 a").click();
  await expect(page).toHaveURL(/\/ext\/motivic-c\/#c-14-4-8$/);
  await expect(page.locator("#c-14-4-8 b")).toHaveText("d₀");
  await expect(page.locator("#gaps + p + div tbody tr")).toHaveCount(6);
  await page.goto("/ext/classical/");
  await expect(page.locator("svg.ext-chart")).toHaveCount(3);
  await page.locator('svg.ext-chart a[href="#c-62-2"]').click();
  await expect(page.locator("#c-62-2 b")).toHaveText("h₅²");
  await page.goto("/classical-stable/stem/14/");
  await expect(page.locator("#adams + p")).toContainText("5 classes");
  await expect(page.locator("#adams + p")).toContainText("at most 2⁵ elements. It has 2²");
  for (const path of ["/ext/", "/ext/classical/", "/ext/motivic-c/"]) {
    await page.setViewportSize({ width: 390, height: 844 });
    await page.goto(path);
    expect(await page.evaluate(() => document.documentElement.scrollWidth - innerWidth), path).toBeLessThanOrEqual(0);
  }
  const data = await (await page.request.get("/data/ext/classical-2.json")).json();
  expect(data.rows.length).toBe(360);
  // who computed a table, and what of it Lean has checked: 14 + 4 is in the range, stem 46 not
  const both = ["computation by the atlas", "Lean-verified computation by the atlas"];
  for (const [path, inside] of [
    ["/ext/classical/", "#c-14-4"],
    ["/ext/motivic-c/", "#c-14-4-8"],
    ["/ext/mod-tau/", "#c-14-3-8"],
  ]) {
    await page.goto(path);
    await expect(page.locator(".computed-line .badge"), path).toHaveText(both);
    await expect(page.locator(".computed-line").nth(1)).toContainText("stem + filtration ≤ 30");
    await expect(page.locator(`${inside} .lean-mark`)).toHaveCount(1);
    await expect(page.locator("#stem-46 + td .lean-mark")).toHaveCount(0);
  }
  for (const path of ["/ext/mod-tau/higher/", "/ext/mod-tau/2/", "/ext/odd/", "/ext/odd/3/"]) {
    await page.goto(path);
    await expect(page.locator(".computed-line .badge"), path).toHaveText(["computation by the atlas"]);
    await expect(page.locator("li .lean-mark"), path).toHaveCount(0);
  }
  await page.locator(".computed-line .badge").click();
  await expect(page).toHaveURL(/\/ext\/#labels$/);
  expect(w.errors).toEqual([]);
});

test("the cofibre of τ: every differential of the chart is in the table, and a class leads to the page over ℂ", async ({
  page,
  baseURL,
}) => {
  const w = watch(page, baseURL);
  await page.goto("/ext/mod-tau/");
  await expect(page.locator("svg.ext-chart")).toHaveCount(3);
  await page.locator('svg.ext-chart a[href="#c-15-1-8"]').click();
  await expect(page.locator("#c-15-1-8")).toContainText("d₂ = h₀h₃²");
  await expect(page.locator("#c-14-3-8")).toContainText("hit by d₂ of h₄");
  await expect(page.locator("#c-5-3-3 .bar")).toHaveText("h₁⁴");
  await page.locator("#c-5-3-3 a").click();
  await expect(page).toHaveURL(/\/ext\/motivic-c\/#c-4-4-4$/);
  // the small complexes: v₁ on the cofibre of 2, and from its class to the one on the top cell
  await page.goto("/ext/mod-tau/2/");
  await expect(page.locator("#c-2-1-1 b")).toHaveText("h₁[1]");
  await page.locator('#c-19-4-10 a[href^="/ext/"]').click();
  await expect(page).toHaveURL(/\/ext\/mod-tau\/#c-18-4-10$/);
  await expect(page.locator("#c-18-4-10")).toContainText("d₂ = h₀²e₀");
  // the stems 61 to 95: what is not settled is said, and a differential to stem 60 leads to the other page
  await page.goto("/ext/mod-tau/2/higher/");
  await expect(page.locator("#c-95-4-49")).toContainText("d₂ to d₁₄ vanish");
  await page.locator('#stem-61 + td a[href^="/ext/mod-tau/2/#c-60-"]').first().click();
  await expect(page).toHaveURL(/\/ext\/mod-tau\/2\/#c-60-/);
  await expect(page.locator("li:target")).toContainText("hit by");
  await page.setViewportSize({ width: 390, height: 844 });
  for (const path of ["", "2/", "eta/", "nu/", "higher/", "2/higher/", "eta/higher/", "nu/higher/"]) {
    await page.goto(`/ext/mod-tau/${path}`);
    await expect(page.locator("svg.ext-chart")).toHaveCount(3);
    expect(await page.evaluate(() => document.documentElement.scrollWidth - innerWidth), path).toBeLessThanOrEqual(0);
    // every link to a line, on the same page or the one for the sphere, has its target
    const ids = await page.locator("main [id]").evaluateAll((es) => es.map((e) => e.id));
    const links = await page
      .locator('main a[href^="#"], main svg a')
      .evaluateAll((es) => es.map((e) => e.getAttribute("href").slice(1)));
    expect(
      links.filter((x) => !ids.includes(x)),
      path,
    ).toEqual([]);
  }
  expect(w.errors).toEqual([]);
});

test("the odd primes: one page per prime, and every link to a class has its line", async ({ page, baseURL }) => {
  const w = watch(page, baseURL);
  await page.goto("/ext/odd/");
  await expect(page.locator("tbody").first().locator("tr")).toHaveCount(8);
  await page.locator('tbody a[href="/ext/odd/3/"]').click();
  await expect(page.locator("svg.ext-chart")).toHaveCount(1);
  await expect(page.locator("#c-10-2 th")).toHaveText("β₁");
  await expect(page.locator("#stem-34 + td + td")).toHaveText("1");
  await page.setViewportSize({ width: 390, height: 844 });
  for (const p of [3, 5, 7, 11, 13, 17, 19, 23]) {
    await page.goto(`/ext/odd/${p}/`);
    expect(await page.evaluate(() => document.documentElement.scrollWidth - innerWidth), String(p)).toBeLessThanOrEqual(0);
    const ids = await page.locator("main [id]").evaluateAll((es) => es.map((e) => e.id));
    const links = await page.locator('main a[href^="#"]').evaluateAll((es) => es.map((e) => e.getAttribute("href").slice(1)));
    expect(links.filter((x) => !ids.includes(x)), String(p)).toEqual([]);
  }
  expect(w.errors).toEqual([]);
});

test("over ℝ: ten printed tables, with the power of ρ written, and no scrolling sideways on a phone", async ({ page, baseURL }) => {
  const w = watch(page, baseURL);
  await page.goto("/ext/motivic-r/");
  await expect(page.locator("main table")).toHaveCount(10);
  await expect(page.locator("#table-12 ~ .tablewrap").first().locator("tbody tr")).toHaveCount(10);
  await expect(page.locator('main nav.subnav [aria-current="page"]')).toHaveText("Over ℝ");
  await page.setViewportSize({ width: 390, height: 844 });
  expect(await page.evaluate(() => document.documentElement.scrollWidth - innerWidth)).toBeLessThanOrEqual(0);
  expect(w.errors).toEqual([]);
});

test("Ext over ℝ: a chart for each coweight, and every circle leads to its class", async ({ page, baseURL }) => {
  const w = watch(page, baseURL);
  await page.goto("/ext/motivic-r/classes/");
  await expect(page.locator("main svg.ext-chart[viewBox]")).toHaveCount(13);
  const hrefs = await page.locator(".ext-chart a").evaluateAll((as) => as.map((a) => a.getAttribute("href").slice(1)));
  const ids = new Set(await page.locator("main [id]").evaluateAll((es) => es.map((e) => e.id)));
  expect(hrefs.length).toBeGreaterThan(300);
  expect(hrefs.filter((x) => !ids.has(x))).toEqual([]);
  await expect(page.locator('main nav.subnav [aria-current="page"]')).toHaveText("Over ℝ: classes");
  await page.setViewportSize({ width: 390, height: 844 });
  expect(await page.evaluate(() => document.documentElement.scrollWidth - innerWidth)).toBeLessThanOrEqual(0);
  expect(w.errors).toEqual([]);
});

test("the explainer: its numbers are the large table's, and the pages it serves link it", async ({ page, baseURL }) => {
  const w = watch(page, baseURL);
  await page.goto("/ext/explainer/");
  await expect(page.locator("h1")).toHaveText("What a spectral sequence is, in plain words");
  await expect(page.locator('main nav.subnav [aria-current="page"]')).toHaveText("In plain words");
  // the worked stem: the same three numbers the large table shows for it
  const bound = page.locator("#bound + p");
  const large = await (await page.request.get("/data/ext/large-2.json")).json();
  const stems = await (await page.request.get("/data/ext/stem-bounds-2.json")).json();
  const [, e2, e3] = large.rows.find(([k]) => k === 126);
  const [, , , b] = stems.rows.find(([k]) => k === 126);
  await expect(bound).toContainText(`${e2} classes`);
  await expect(bound).toContainText(`leave ${e3} of them`);
  await expect(bound).toContainText(`leave ${b}`);
  await expect(bound).toContainText("not known");
  // the honest section: one small range of cmot is checked in Lean, and no claim beyond it
  await expect(page.locator("#layers ~ ol li").nth(1)).toContainText("certificate");
  await expect(page.locator("main")).toContainText("Beyond that range, and for products, differentials and algnov, nothing is.");
  await expect(page.locator("main")).toContainText("they say nothing about the program elsewhere");
  await expect(page.locator("main")).toContainText("they prove no stable stem.");
  // the four pages that carry readers here
  for (const [path, sel] of [
    ["/ext/", "main p.lede"],
    ["/tools/", "main p.lede"],
    ["/lean/", "main p.lede"],
    ["/classical-stable/stem/126/", "#adams + p"],
  ]) {
    await page.goto(path);
    await expect(page.locator(`${sel} a[href^="/ext/explainer/"]`), path).toHaveCount(1);
  }
  await page.setViewportSize({ width: 390, height: 844 });
  await page.goto("/ext/explainer/");
  expect(await page.evaluate(() => document.documentElement.scrollWidth - innerWidth)).toBeLessThanOrEqual(0);
  expect(w.errors).toEqual([]);
});

test("the first unknown stable stem: the question as heading, the answers, and links to it", async ({
  page,
  baseURL,
}) => {
  const w = watch(page, baseURL);
  await page.goto("/first-unknown-stable-stem/");
  await expect(page.locator("h1")).toHaveText("What is the first unknown stable stem?");
  await expect(page.locator("main p.lede")).toContainText("By the standard published table it is stem 84");
  await expect(page.locator("#stem-84 + p")).toContainText("(ℤ/2)⁵ ⊕ (ℤ/3)²");
  const stems = await (await page.request.get("/data/ext/stem-bounds-2.json")).json();
  await expect(page.locator("#edge + p")).toContainText("From stem 94 on the atlas mostly has only bounds");
  expect(stems.rows[0][0]).toBe(91);
  await page.setViewportSize({ width: 390, height: 844 });
  expect(await page.evaluate(() => document.documentElement.scrollWidth - innerWidth)).toBeLessThanOrEqual(0);
  for (const path of ["/classical-stable/", "/classical-stable/stem/85/", "/open/"]) {
    await page.goto(path);
    await expect(page.locator('main a[href="/first-unknown-stable-stem/"]'), path).toHaveCount(1);
  }
  expect(w.errors).toEqual([]);
});

test("the page of a stable stem to 60 names its generators and products (SPEC §13.52)", async ({ page }) => {
  await page.goto("/classical-stable/stem/20/");
  const rows = page.locator("table.elements tbody tr");
  await expect(rows).toHaveCount(2);
  await expect(rows.first().locator("td").first()).toHaveText("8");
  await rows.first().locator("a").first().click();
  await expect(page).toHaveURL(/\/ext\/classical\/#/);
  await expect(page.locator(":target")).toHaveCount(1);
  await page.goto("/classical-stable/stem/4/"); // zero: nothing to name
  await expect(page.locator("#generators")).toHaveCount(0);
  await page.goto("/classical-stable/stem/61/"); // beyond the table
  await expect(page.locator("#generators")).toHaveCount(0);
});

test("the drawer gives the order of the 2-primary part on the integral base too (SPEC §2.3.2)", async ({ page }) => {
  const dd = page.locator("#drawer dt", { hasText: /^Known$/ }).locator("xpath=following-sibling::dd[1]");
  await page.goto("/classical-unstable/#cell=8_46"); // after Baer; the integral base has the 5-primary part only
  await expect(dd).toContainText("2-primary torsion of order between");
  await expect(dd.locator('a[href*="baer_orders_stems_33_50"]')).toBeVisible();
  await page.goto("/classical-unstable/?base=two_primary#cell=8_46");
  await expect(dd).toContainText("2-primary torsion of order between");
  await expect(dd).toHaveCount(1); // once, on its own base
  await page.goto("/classical-unstable/#cell=8_15"); // a whole group: nothing to add
  await expect(page.locator("#drawer")).toBeVisible();
  await expect(dd).toHaveCount(0);
});

test("a stem's page says which Ext classes Lean has checked, and that this proves no group (SPEC §13.46)", async ({ page }) => {
  const line = page.locator("#adams ~ p", { hasText: "Lean has checked" });
  await page.goto("/classical-stable/stem/3/");
  await expect(line).toContainText("exactly 3 classes with stem + filtration ≤ 30");
  await expect(line).toContainText("does not prove the group");
  await expect(line).not.toContainText("another way");
  await page.goto("/classical-stable/stem/2/"); // the group itself is proved, without Ext
  await expect(line).toContainText("another way");
  await page.goto("/classical-stable/stem/30/"); // every class lies beyond the range
  await expect(page.locator("#adams")).toBeVisible();
  await expect(line).toHaveCount(0);
});

test("the page of a sphere names Toda's generators at 2, and so does the drawer (SPEC §13.53)", async ({ page }) => {
  await page.goto("/classical-unstable/s/7/");
  const row = page.locator("table.elements tbody tr").filter({ has: page.locator('a[href="#pi-14"]') });
  await expect(row.locator("td").nth(1)).toHaveText("8"); // sigma' has order 8
  await row.locator('a[href*="/stem/7/"]').first().click(); // at 2; the generator at 3 links there too
  await expect(page.locator("#generators")).toBeVisible();
  await page.goto("/classical-unstable/s/35/"); // no table of generators reaches it
  await expect(page.locator("#generators")).toHaveCount(0);
  await page.goto("/classical-unstable/#cell=7_14");
  await expect(page.getByText("at the prime 2:")).toBeVisible();
});
