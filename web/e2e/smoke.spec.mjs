import { test, expect } from "@playwright/test";
import { readFileSync } from "node:fs";

const OWN = (u, base) => new URL(u).host === new URL(base).host;

function watch(page, baseURL) {
  const foreign = [];
  const errors = [];
  page.on("request", (r) => { if (!OWN(r.url(), baseURL)) foreign.push(r.url()); });
  page.on("pageerror", (e) => errors.push(String(e)));
  page.on("console", (m) => { if (m.type() === "error") errors.push(m.text()); });
  return { foreign, errors };
}

test("home opens on the classical unstable atlas and lists every atlas", async ({ page, baseURL }) => {
  const w = watch(page, baseURL);
  await page.goto("/");
  await expect(page.locator("h1")).toHaveText("Atlas of Spheres");
  await expect(page.locator("nav.lcars a[data-atlas]")).toHaveCount(7);
  await expect(page.locator('nav.lcars a[aria-current="page"]')).toHaveAttribute("data-atlas", "classical_unstable");
  await expect(page.locator("#grid button.cell").first()).toBeVisible();
  await expect(page.locator(".cards.atlases .card")).toHaveCount(7);
  expect(w.foreign).toEqual([]);
  expect(w.errors).toEqual([]);
});

test("motivic explorer: filters drive the URL, drawer opens and closes, picker keeps the view", async ({ page, baseURL }) => {
  const w = watch(page, baseURL);
  await page.goto("/motivic-unstable/");
  await expect(page.locator("#grid button.cell").first()).toBeVisible();
  expect(await page.locator("#grid button.cell").count()).toBeGreaterThan(10);
  await expect(page.locator('nav.lcars button[data-level="sections"]')).toHaveAttribute("aria-pressed", "true");   // sections by default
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
  await page.locator("details.spheres > summary").click();
  await page.locator('a[data-path="/motivic-unstable/s/2-1/"]').click();
  await expect(page).toHaveURL(/\/motivic-unstable\/s\/2-1\/\?base=C$/);
  await expect(page.locator('#grid button.cell[aria-label*="a = 6, b = 4"]')).toContainText("Z/12");
  expect(w.foreign).toEqual([]);
  expect(w.errors).toEqual([]);
});

test("console: hovering an atlas previews it, the guess button only works by hovering", async ({ page, baseURL }) => {
  const w = watch(page, baseURL);
  await page.goto("/classical-unstable/");
  const grid = page.locator("#grid");
  await expect(grid.locator("caption")).toContainText("Showing groups");
  await page.locator('nav.lcars a[data-atlas="motivic_stable"]').hover();
  await expect(grid).toHaveClass(/preview/);
  await expect(grid.locator("caption")).toContainText("Preview of Motivic, stable");
  await expect(page.locator(".atlas-heading")).toContainText("Preview");             // the heading names the previewed atlas
  await expect(page.locator("#lc-status")).toContainText("Click to open");
  await page.locator("p.lede").hover();
  await expect(grid).not.toHaveClass(/preview/);
  await expect(page.locator(".atlas-heading")).toHaveText("Classical, unstable");
  await expect(grid.locator(".cell.guess")).toHaveCount(0);
  const g = page.locator("nav.lcars [data-guess]");
  await g.hover();
  await expect(grid.locator(".cell.guess").first()).toBeVisible();                // after the 250 ms hover delay
  expect(await grid.locator(".cell.guess").count()).toBeGreaterThan(10);
  await expect(page.locator("#counter")).toContainText("wild guesses, not mathematics");
  await g.click();
  await expect(page).toHaveURL(/\/classical-unstable\/$/);                    // pressing does nothing
  await expect(page.locator("#lc-status")).toContainText("cannot be pressed");
  await page.locator("h1").hover();
  await expect(grid.locator(".cell.guess")).toHaveCount(0);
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
  await expect(d).toContainText("isomorphism by pi_3_2_of_s_2_1");
  expect(w.errors).toEqual([]);
});

test("the drawer of stem 19 explains 264, and the notes page lists the note", async ({ page, baseURL }) => {
  const w = watch(page, baseURL);
  await page.goto("/classical-stable/#cell=_.19");
  const d = page.locator("#drawer");
  await expect(d).toBeVisible();
  await expect(d).toContainText("Why this number?");
  await expect(d).toContainText("Why Bernoulli numbers");
  await expect(d).not.toContainText("What it means");
  await d.getByRole("link", { name: "All notes →" }).first().click();
  await expect(page.locator("h1")).toHaveText("Notes");
  await expect(page.locator("#image_of_j_orders")).toBeVisible();
  await page.goto("/classical-stable/#cell=_.7");
  await expect(d).toContainText("What it means");
  await expect(d).toContainText("Exotic spheres");
  expect(w.errors).toEqual([]);
});

test("a cell with nothing catalogued can still be opened", async ({ page, baseURL }) => {
  const w = watch(page, baseURL);
  await page.goto("/classical-stable/");
  const cell = page.getByRole("button", { name: /^k = 20\b.*: nothing catalogued here/ });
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
  await expect(page.locator(".value .katex")).toBeVisible();
  await expect(page.locator("ul.links")).toContainText("Complex realization");
  await page.goto("/classical-unstable/");
  await expect(page.locator("#grid a.cell").first()).toBeVisible();
  await expect(page.locator("#controls")).toBeHidden();
  await ctx.close();
});

test("every page in the sitemap is HTML with one h1", async ({ request, baseURL }) => {
  const xml = readFileSync("dist/sitemap.xml", "utf8");
  const paths = [...xml.matchAll(/<loc>[^<]*?(\/[^<]*)<\/loc>/g)].map((m) => new URL(m[1], baseURL).pathname);
  expect(paths.length).toBeGreaterThan(100);
  for (const p of paths) {
    const r = await request.get(p);
    expect(r.status(), p).toBe(200);
    expect(r.headers()["content-type"], p).toContain("text/html");
    expect(((await r.text()).match(/<h1[ >]/g) || []).length, p).toBe(1);
  }
});

test("search metadata: the dataset, breadcrumbs, canonicals and the sitemap agree", async ({ request }) => {
  const ld = (html) => [...html.matchAll(/<script type="application\/ld\+json">([\s\S]*?)<\/script>/g)].map((m) => JSON.parse(m[1]));
  const canon = (html) => new URL(html.match(/<link rel="canonical" href="([^"]*)"/)[1]).pathname;
  const home = await (await request.get("/")).text();
  const ds = ld(home)[0]["@graph"].find((x) => x["@type"] === "Dataset");
  expect(ds.license).toContain("creativecommons.org/licenses/by/4.0");
  const dl = await request.get(new URL(ds.distribution[0].contentUrl).pathname);
  expect(dl.status()).toBe(200);
  expect(dl.headers()["content-type"]).toContain("json");
  const entry = await (await request.get("/motivic-unstable/e/pi_1_0_of_s_2_1/")).text();
  expect(ld(entry)[0].itemListElement.map((x) => x.name)).toEqual(["Atlases", "Motivic unstable homotopy groups of spheres", "The 𝔸¹-fundamental sheaf of ℙ¹"]);
  expect(await (await request.get("/c2-unstable/s/2-2/")).text()).toContain("<title>Homotopy groups of S^{2σ}, C₂-equivariant unstable");
  // a paged atlas's landing page points to its default sphere; the sitemap has the sphere and not the landing page
  const landing = canon(await (await request.get("/motivic-unstable/")).text());
  expect(landing).toMatch(/^\/motivic-unstable\/s\/\d+-\d+\/$/);
  const xml = readFileSync("dist/sitemap.xml", "utf8");
  expect(xml).toContain(`${landing}</loc>`);
  expect(xml).not.toContain("/motivic-unstable/</loc>");
  expect(xml).not.toContain("/contribute/</loc>");
});

// ---------- write path (SPEC §14); local dev server only ----------
const LIVE = !!process.env.SMOKE_BASE_URL;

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
  await page.selectOption("#f-atlas", "classical_unstable");               // the reader may switch atlas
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

test("expert votes: one per browser, switchable, listed", async ({ page, baseURL }) => {
  test.skip(LIVE, "never vote on a live site");
  const w = watch(page, baseURL);
  await page.goto("/motivic-unstable/e/pi_1_0_of_s_2_1/");
  const box = page.locator(".actions .votes").first();
  const confirm = box.locator("button.vote.confirm");
  await expect(confirm).toHaveText("✓ confirm 0");
  // privacy notice: nothing is stored in the browser before the first vote (assess's storage test)
  const stored = () => page.evaluate(() => ({ local: { ...localStorage }, session: sessionStorage.length, cookies: document.cookie }));
  expect(await stored()).toEqual({ local: {}, session: 0, cookies: "" });
  await confirm.click();
  await expect(confirm).toHaveText("✓ confirm 1");
  await expect(confirm).toHaveAttribute("aria-pressed", "true");
  const after = await stored();
  expect(Object.keys(after.local).sort()).toEqual(["spheres-token", "spheres-votes"]);
  expect(after.local["spheres-token"]).toMatch(/^[0-9a-f]{32}$/);
  expect(after.cookies).toBe("");
  await box.locator("button.vote.doubt").click();
  await box.locator("textarea").fill("e2e doubt");
  await box.locator("button", { hasText: "Send doubt" }).click();
  await expect(box.locator("button.vote.doubt")).toHaveText("⚑ doubt 1");
  await expect(confirm).toHaveText("✓ confirm 0");
  await page.reload();
  await expect(page.locator(".actions .votes button.vote.doubt").first()).toHaveAttribute("aria-pressed", "true");
  await page.goto("/votes/doubts/");
  await expect(page.locator("#votelist")).toContainText("1 open");
  await expect(page.locator("#votelist")).not.toContainText("e2e doubt");     // private until a moderator publishes it
  await page.goto("/mod/doubts");
  await page.locator("form.modform.inline button", { hasText: "Publish reason" }).click();
  await page.goto("/votes/doubts/");
  await expect(page.locator("#votelist")).toContainText("e2e doubt");
  expect(w.foreign).toEqual([]);
  expect(w.errors).toEqual([]);
});

test("a selected cell stays framed, and the console opens the corresponding cell in another atlas", async ({ page, baseURL }) => {
  const w = watch(page, baseURL);
  await page.goto("/motivic-unstable/?base=C");
  await page.locator('#grid button.cell[aria-label*="a = 6, b = 4"]').click();
  await expect(page).toHaveURL(/\?base=C#cell=3\.2_6\.4$/);
  await page.keyboard.press("Escape");                                          // closing the drawer keeps the selection
  await expect(page.locator("#drawer")).toBeHidden();
  await expect(page).toHaveURL(/#sel=3\.2_6\.4$/);
  await expect(page.locator("#grid td.selected")).toHaveCount(1);
  await expect(page.locator("#grid td.selected button")).toContainText("Z/12");
  await expect(page.locator("#grid td.selected button")).toBeFocused();
  // complex realization: pi_{6,4}(S^{3,2}) over C -> pi_6(S^3), outlined in the preview, opened on click
  const cu = page.locator('nav.lcars a[data-atlas="classical_unstable"]');
  await expect(cu).toHaveAttribute("href", "/classical-unstable/#sel=3_6&from=motivic_unstable:3.2_6.4");
  await cu.hover();
  await expect(page.locator("#grid.preview td.selected")).toHaveCount(1);
  await expect(page.locator("#lc-status")).toContainText("Complex realization");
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
  await expect(page.locator('nav.lcars a[data-atlas="classical_stable"]')).toHaveAttribute("href", "/classical-stable/");
  expect(await page.evaluate(() => localStorage.length + sessionStorage.length)).toBe(0);    // the URL holds it all
  expect(w.foreign).toEqual([]);
  expect(w.errors).toEqual([]);
});

test("links to other atlases keep the base, and a cell's link can be copied", async ({ page, context, baseURL }) => {
  const w = watch(page, baseURL);
  // a map into this atlas, evaluated over C in the other: pi^s_3 -> pi_{3,1}(1) over C, where it is Z/24
  await page.goto("/classical-stable/#cell=_.3");
  const toMot = page.locator("#drawer ul.links a[href^='/motivic-stable/']").first();
  await expect(toMot).toHaveAttribute("href", /^\/motivic-stable\/\?base=C#cell=_\.3\.1&/);
  await toMot.click();
  await expect(page.locator("#drawer")).toContainText("Z/24");
  await expect(page.locator('nav.lcars button[data-base="C"]')).toHaveAttribute("aria-pressed", "true");
  // real realization is defined over R only
  await page.goto("/classical-unstable/#cell=2_3");
  await expect(page.locator("#drawer ul.links a[href*='#cell=5.3_3.0']")).toHaveAttribute("href", /\?base=R#/);
  // a map out of this atlas that keeps the base: stabilization over C opens the stable atlas over C
  await page.goto("/motivic-unstable/s/3-2/?base=C#sel=3.2_2.2");
  await expect(page.locator('nav.lcars a[data-atlas="motivic_stable"]')).toHaveAttribute("href", /^\/motivic-stable\/\?base=C#sel=/);
  // clicking a cell writes its address; Copy link copies it without the round-trip note
  await context.grantPermissions(["clipboard-read", "clipboard-write"]);
  await page.goto("/motivic-unstable/?base=C");
  await page.locator('#grid button.cell[aria-label*="a = 6, b = 4"]').click();
  await expect(page).toHaveURL(/\/motivic-unstable\/\?base=C#cell=3\.2_6\.4$/);
  await page.locator("#drawer [data-copy-link]").click();
  await expect(page.locator("#drawer [data-copy-link]")).toHaveText("Link copied");
  expect(await page.evaluate(() => navigator.clipboard.readText())).toBe(`${baseURL}/motivic-unstable/?base=C#cell=3.2_6.4`);
  expect(w.errors).toEqual([]);
});
