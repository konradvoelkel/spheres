// The explorer: the grid, its map, the console, the drawer, the signs.
import { test, expect } from "@playwright/test";
import { existsSync, readFileSync } from "node:fs";
import { FIRST_SCREEN, LIVE, ONLY_CHROMIUM, watch } from "./common.mjs";

test("the grid's box keeps its height while the data are fetched", async ({ page }) => {
  let release;
  const held = new Promise((r) => (release = r));
  await page.route(/\/classical-unstable\.[0-9a-f]+\.js$/, async (route) => {
    await held;
    await route.continue();
  });
  const fetched = page.waitForRequest(/\/classical-unstable\.[0-9a-f]+\.js$/);
  await page.goto("/classical-unstable/", { waitUntil: "commit" });
  await fetched;
  const height = () => page.locator(".gridwrap").evaluate((e) => e.getBoundingClientRect().height);
  expect(await height()).toBeGreaterThan(200);
  release();
  await expect(page.locator("html[data-grid=ready]")).toBeAttached();
  expect(await height()).toBeGreaterThan(200);
});

test("home opens on the classical unstable atlas and lists every atlas", async ({ page, baseURL }) => {
  const w = watch(page, baseURL);
  await page.goto("/");
  await expect(page.locator("h1")).toHaveText("Homotopy groups of spheres: tables in 8 atlases");
  await expect(page.locator("nav.lcars a[data-atlas]")).toHaveCount(22);
  await expect(page.locator('nav.lcars a[aria-current="page"]')).toHaveAttribute("data-atlas", "classical_unstable");
  await expect(page.locator("#grid button.cell").first()).toBeVisible();
  await expect(page.locator(".cards.atlases .card")).toHaveCount(22);
  expect(w.foreign).toEqual([]);
  expect(w.errors).toEqual([]);
});

test("the split groups: a page for each group, its picker, a cell and the compact group it maps to", async ({
  page,
  baseURL,
}) => {
  const w = watch(page, baseURL);
  await page.goto("/motivic-sp/?base=C");
  await expect(page.locator(".sphere-pick summary")).toContainText("choose a group (5)");
  const cell = page.locator('#grid button.cell[aria-label*="a = 10, b = 6"]');
  await expect(cell).toContainText("Z/120");
  // the grid starts at weight 0, and weight 6 lies above its window
  await page.getByRole("button", { name: "Whole grid" }).click();
  await cell.click();
  await expect(page.locator("#drawer")).toContainText("Theorem 7.5");
  await expect(page.locator('#drawer a[href^="/classical-sp/#cell=2_10"]').first()).toBeVisible();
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
    ["motivic_exceptional", "classical_exceptional"],
  ]) {
    const [a, b] = [await box(split), await box(compact)];
    expect(Math.abs(a.x - b.x)).toBeLessThan(1);
    expect(a.y + a.height).toBeLessThanOrEqual(b.y);
  }
  await page.goto("/motivic-exceptional/s/e8/");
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
  await grid.locator('button.cell[aria-label^="i = 58, n = 2:"]').click(); // π₅₈(S²): open / unknown
  await expect(drawer).toBeVisible();
  await expect(drawer.locator("dt", { hasText: /^Status$/ }).locator("xpath=following-sibling::dd[1]")).toHaveText(
    "open / unknown; the bound under “Known” is proved in the literature", // SPEC §5.2
  );
  // after "All values here" and "Known", then the link to /open/ last
  expect((await dt.allTextContents()).slice(-4)).toEqual(["All values here", "Known", "Wild guess", "Open problems"]);
  const guess = drawer.locator("dt", { hasText: /^Wild guess$/ }).locator("xpath=following-sibling::dd[1]");
  await expect(guess.locator(".open-guess .guess-val")).toContainText("Z/2");
  await expect(guess).toContainText("⚂");
  await expect(guess).toContainText("not mathematics: as if suspension (stabilization) were an isomorphism here");
  // ... and links to its own row among its atlas's open cells, /open/<atlas>/ (Konrad, 2026-12-07)
  const openLink = drawer.locator("dt", { hasText: /^Open problems$/ }).locator("xpath=following-sibling::dd[1]//a");
  await expect(openLink).toHaveAttribute("href", "/open/classical-unstable/#cell-classical_unstable-2_58");
  // a cell with a known value has none
  await drawer.locator("[data-close]").click();
  // far from the cell opened before: focus brings it into view on the map, as Tab would
  await grid.locator('button.cell[aria-label^="i = 3, n = 2:"]').focus();
  await grid.locator('button.cell[aria-label^="i = 3, n = 2:"]').click(); // π₃(S²) = ℤ
  await expect(drawer.locator("dt", { hasText: /^Value$/ })).toBeVisible();
  await expect(drawer.locator("dt", { hasText: /^Wild guess$/ })).toHaveCount(0);
  await expect(drawer.locator("dt", { hasText: /^Open problems$/ })).toHaveCount(0);
  // the row exists, once, and is the target
  await page.goto("/open/classical-unstable/#cell-classical_unstable-2_58");
  const openRow = page.locator('tr[id="cell-classical_unstable-2_58"]');
  await expect(openRow).toHaveCount(1);
  await expect(openRow).toBeInViewport();
  await expect(openRow.locator(".open-guess").first()).toContainText("⚂"); // one guess per base
  // /maps/: "proved" is the literature's, and the Lean link says how far Lean is (Konrad, 2026-12-07)
  await page.goto("/maps/#rule-heller_ormsby_iso"); // the address until 2026-12-23: forwarded to its map's page (SPEC §9.15)
  await expect(page).toHaveURL(/\/maps\/c2_stable_realization\/#rule-heller_ormsby_iso$/);
  const ho = page.locator('.row:has(> [id="rule-heller_ormsby_iso"])');
  await expect(ho.locator(".badge.proved")).toHaveText("proved in the literature");
  await expect(ho).toContainText("Lean statement (proof not yet formalized)");
  // a link to a collapsed statement on /lean/ opens it; its summary is text, not a link
  await page.goto("/lean/#lean-heller_ormsby_iso"); // the address until 2026-12-23: forwarded (SPEC §9.15)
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

test("a copied value says in words where it comes from; a map shows its strongest statement", async ({
  page,
  baseURL,
}) => {
  const w = watch(page, baseURL);
  await page.goto("/motivic-stable/?base=R#cell=_.11.2");
  const d = page.locator("#drawer");
  const how = d.locator("dt", { hasText: /^How$/ }).locator("xpath=following-sibling::dd[1]");
  await expect(how).toContainText(/^Copied from .* along C₂-realization\. The map is an isomorphism there: /);
  await expect(how.locator("a").first()).toHaveAttribute("href", /^\/c2-stable\/.*#cell=_\.11\.2$/);
  await expect(d.locator("dl")).not.toContainText("c2_stable_realization"); // names, not ids
  await page.goto("/classical-unstable/#cell=3_6");
  const li = d
    .locator("section.links li li")
    .filter({ has: page.locator('a[href*="/motivic-unstable/s/3-2/"][href*="6.4"]') });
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
  await page.goto(`${baseURL}/classical-so/#cell=inf_3`);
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
  // the addresses until 2026-12-23: the page's name was Dissent, and an entry was an anchor on it (SPEC §9.15)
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
    await page.waitForSelector(".gridwrap.map.far"); // not `expect`, which holds up the flight in Firefox and WebKit
    // a key says what the marks mean; a group known at one prime only is not marked like a whole one
    await expect(page.locator(".map-key")).toContainText("only a part of the group");
    const ground = (selector) =>
      page
        .locator(selector)
        .first()
        .evaluate((n) => getComputedStyle(n).backgroundImage);
    expect(await ground("#grid .cell.partial")).toContain("gradient");
    expect(await ground('#grid .cell[data-status="proved"]:not(.partial, .gap, .lean)')).toBe("none");
    // an open group is a frame, told apart without its colour
    await expect(page.locator('#grid .cell[data-status="open_unknown"]').first()).toHaveCSS("box-shadow", /inset/);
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
    // as above: under load the polling of `expect` holds up the frames of the flight (22 s without one were measured)
    await page.waitForSelector(".gridwrap.map.far");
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
  // Serre's rational groups are in the atlas: under ⊗ℚ the cell shows a proved value (SPEC §4.11)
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

test("links to other atlases keep the base, and a cell's link can be copied", async ({
  page,
  context,
  baseURL,
  browserName,
}) => {
  test.skip(browserName !== "chromium", ONLY_CHROMIUM);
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
  await expect.poll(async () => Math.abs((await top()) - before - 80)).toBeLessThan(1.5); // WebKit: 79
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
  for (let i = 0; i < 80 && (await rows.count()) === 20; i++) {
    await page.keyboard.press("ArrowRight");
    await page.waitForTimeout(50); // Firefox and WebKit draw more slowly than the keys come
  }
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

test("a font that arrives after the grid is measured does not leave the start cell outside the map", async ({
  browser,
  baseURL,
}) => {
  const ctx = await browser.newContext({ baseURL, viewport: { width: 390, height: 844 }, hasTouch: true });
  const page = await ctx.newPage();
  let release;
  const held = new Promise((r) => (release = r));
  await page.route(/\.woff2$/, async (route) => {
    await held;
    await route.continue();
  });
  await page.goto("/classical-unstable/", { waitUntil: "commit" });
  await expect(page.locator("html")).toHaveAttribute("data-grid", "ready");
  const height = () => page.locator("#grid").evaluate((t) => t.offsetHeight);
  const before = await height();
  release();
  await expect.poll(height).not.toBe(before);
  await page.locator(".gridwrap.map").scrollIntoViewIfNeeded();
  await expect(page.locator("#grid td[data-start]")).toBeInViewport();
  await ctx.close();
});

test("on a phone the home page loads one small file of the grid; a cell, a filter and the whole grid load what they need", async ({
  browser,
  baseURL,
}) => {
  const ctx = await browser.newContext({ baseURL, viewport: { width: 390, height: 844 }, hasTouch: true });
  const page = await ctx.newPage();
  const w = watch(page, baseURL);
  let files = [];
  page.on("request", (r) => {
    const name = /\/assets\/data\/([\w-]+)\.[0-9a-f]{12}\.js$/.exec(r.url())?.[1];
    if (name) files.push(name);
  });
  const counter = page.locator("#counter");
  const open = async (query = "") => {
    await page.goto("about:blank");
    files = [];
    await page.goto(`/${query}`);
    await expect(page.locator("html")).toHaveAttribute("data-grid", "ready");
  };
  await open();
  await expect(counter).toContainText("cells shown here");
  const all = Number.parseInt(await counter.innerText(), 10); // the build's count: not all cells are here
  expect(all).toBeGreaterThan(3000);
  expect(files).toEqual(["classical-unstable"]);
  // a cell: its details, the names of the results, and the cards
  await page.locator('#grid button.cell[aria-label^="i = 6, n = 3:"]').dispatchEvent("click");
  await expect(page.locator("#drawer")).toContainText("Z/12");
  await expect(page.locator("#cards")).toBeAttached();
  expect(files.slice(1).sort()).toEqual(["classical-unstable-cards", "classical-unstable-cells", "items"]);
  // a filter counts all cells of the grid, not only those drawn
  await open("?status=proved,announced,conditional,conjecture");
  await expect(counter).toContainText("cells shown here");
  const settled = Number.parseInt(await counter.innerText(), 10);
  expect(files).toEqual(["classical-unstable", "classical-unstable-more", "classical-unstable-more"]);
  expect(settled).toBeGreaterThan(1000);
  expect(settled).toBeLessThan(all);
  await expect(page.locator("#grid tbody tr")).toHaveCount(20);
  expect(w.errors).toEqual([]);
  await ctx.close();
});

test("a piece of the grid's data that does not load is named, and the page goes on", async ({ page }) => {
  await page.route(/-cells\.[0-9a-f]{12}\.js$/, (route) => route.abort());
  await page.goto("/classical-unstable/#cell=3_6");
  const drawer = page.locator("#drawer");
  await expect(drawer).toContainText("The details of this cell could not be loaded.");
  await expect(drawer.locator(".drawer-title")).toHaveText("i = 6, n = 3");
  await drawer.getByRole("button", { name: "Close" }).click();
  await expect(drawer).toBeHidden();
  // the last step of the grid: the part that stands stays, and a cell in the missing one is not called unknown
  const next = await page.locator("#grid").getAttribute("data-next");
  await page.route(/-more\.[0-9a-f]{12}\.js$/, (route) =>
    route.request().url().endsWith(next) ? route.continue() : route.abort(),
  );
  await page.goto("about:blank");
  await page.goto("/classical-unstable/#cell=60_119");
  await expect(page.locator(".no-cell")).toHaveText(
    "The rest of the grid could not be loaded. Reloading the page may help.",
  );
  await expect(page.locator("#grid tbody tr")).toHaveCount(35);
});

// The signs of the atlases, the rails and the board (SPEC §9.19).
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

test("a cell without a value is framed too when it is selected", async ({ page }) => {
  await page.goto("/classical-stable/");
  await page.waitForFunction(() => document.documentElement.dataset.grid === "ready");
  await page.evaluate(() => document.querySelector("#grid td.empty button").click());
  await expect(page.locator("#grid td.selected.empty")).toHaveCount(1);
  await expect(page.locator("#drawer")).toBeVisible();
});

test("a copied formula pastes as TeX; the drawer leads down to its notes", async ({ page, baseURL, browserName }) => {
  test.skip(browserName !== "chromium", ONLY_CHROMIUM);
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

test("the home page leads to a group as people type it, and says why where there is none", async ({
  page,
  baseURL,
}) => {
  const { foreign, errors } = watch(page, baseURL);
  await page.goto("/");
  const field = page.getByRole("searchbox", { name: "Go to a group" });
  const say = page.locator("form.find-group [role=status]");
  await field.fill("pi_3(S^5)");
  await field.press("Enter");
  await expect(say).toHaveText("π_3(S^5) = 0, since 3 is smaller than 5.");
  await field.fill("π₇(S⁴)");
  await expect(say).toHaveText("");
  await field.press("Enter");
  await expect(page).toHaveURL(/\/classical-unstable\/#cell=4_7$/);
  await expect(page.locator("#drawer")).toContainText("12");
  // one address of every kind opens its cell or page
  for (const [typed, url] of [
    ["20-stem", /\/classical-stable\/stem\/20\/$/],
    ["pi_7(SU(3))", /\/classical-su\/#cell=3_7$/],
    ["pi_6(G_2)", /\/classical-exceptional\/#cell=2_6$/],
    ["pi_{3,2}(S^{2,1})", /\/motivic-unstable\/s\/2-1\/#cell=2\.1_3\.2$/],
    ["pi^{C_2}_{1,0}", /\/c2-stable\/#cell=_\.1\.0$/],
  ]) {
    await page.goto("/");
    await field.fill(typed);
    await page.getByRole("button", { name: "Go", exact: true }).click();
    await expect(page).toHaveURL(url);
    if (!typed.endsWith("stem")) await expect(page.locator("#drawer")).toBeVisible();
    await expect(page.locator(".no-cell")).toHaveCount(0);
  }
  expect(foreign).toEqual([]);
  expect(errors).toEqual([]);
});

test("a browser that refuses to change the address (Safari after 100 changes) still draws and opens cells", async ({
  page,
  baseURL,
}) => {
  const w = watch(page, baseURL);
  await page.addInitScript(() => {
    history.replaceState = () => {
      throw new DOMException("Attempt to use history.replaceState() more than 100 times", "SecurityError");
    };
  });
  await page.goto("/classical-stable/");
  await expect(page.locator("html")).toHaveAttribute("data-grid", "ready");
  await page.locator('#grid button.cell[aria-label^="k = 3:"]').click();
  await expect(page.locator("#drawer")).toContainText("Z/24");
  await page.locator("#drawer").getByRole("button", { name: "Close" }).click();
  await expect(page.locator("#drawer")).toBeHidden();
  expect(w.errors).toEqual([]);
});

// The panel is written by the browser, so the build cannot check its links. A sample of 145,757 cells, over every page
// and base, was read this way once (2026-12-27); here some of each atlas's first page.
test("the panel of a cell: no word of the program, and every link leads somewhere", async ({ page, baseURL }) => {
  test.skip(LIVE, "reads the built pages from the disk");
  test.setTimeout(300_000); // WebKit; Chromium takes half a minute
  const w = watch(page, baseURL);
  const links = new Set();
  const atlases = JSON.parse(readFileSync("dist/data/atlas.json", "utf8")).atlases.map((a) => `/${a.path}/`);
  expect(atlases.length).toBeGreaterThan(10);
  for (const path of atlases) {
    await page.goto(path);
    await expect(page.locator("#grid button.cell").first()).toBeAttached();
    // the statements, notes and corrections come with the first cell that is opened
    await page.locator("#grid button.cell").first().dispatchEvent("click");
    await expect(page.locator("#cards")).toBeAttached();
    const { opened, wrong, hrefs } = await page.evaluate(async () => {
      const all = [...document.querySelectorAll("#grid button.cell")];
      const step = Math.max(1, Math.floor(all.length / 60));
      const some = all.filter((_, i) => i % step === 0);
      const drawer = document.querySelector("#drawer");
      const [wrong, hrefs] = [[], new Set()];
      for (const cell of some) {
        cell.click();
        // each file of details comes with the first of its cells
        while (drawer.hasAttribute("aria-busy")) await new Promise((done) => setTimeout(done, 5));
        const text = drawer.cloneNode(true);
        for (const x of text.querySelectorAll("annotation, code, pre")) x.remove();
        if (drawer.hidden || /undefined|NaN|\[object|@\{/.test(text.textContent))
          wrong.push(cell.getAttribute("aria-label"));
        for (const a of drawer.querySelectorAll("a")) hrefs.add(a.getAttribute("href"));
      }
      return { opened: some.length, wrong, hrefs: [...hrefs] };
    });
    expect(opened, path).toBeGreaterThan(20);
    expect(wrong, path).toEqual([]);
    for (const h of hrefs) links.add(h);
  }
  const pages = new Map();
  const dead = [...links].filter((h) => {
    if (/^(https?:|mailto:)/.test(h)) return false;
    const u = new URL(h, baseURL);
    const file = `dist${u.pathname}${u.pathname.endsWith("/") ? "index.html" : ""}`;
    if (!existsSync(file)) return true;
    if (!u.hash || u.hash.includes("=") || h.startsWith("#")) return false;
    if (!pages.has(file)) pages.set(file, readFileSync(file, "utf8"));
    return !pages.get(file).includes(` id="${decodeURIComponent(u.hash.slice(1))}"`);
  });
  expect(links.size).toBeGreaterThan(500);
  expect(dead).toEqual([]);
  expect(w.errors).toEqual([]);
});

test("a swipe moves the grid, and at its edge the page; so does the wheel (SPEC §9.10)", async ({
  browser,
  baseURL,
  browserName,
}) => {
  test.skip(browserName !== "chromium", "touches are sent through Chromium's protocol");
  const ctx = await browser.newContext({
    baseURL,
    viewport: { width: 390, height: 844 },
    hasTouch: true,
    isMobile: true,
  });
  const page = await ctx.newPage();
  const cdp = await ctx.newCDPSession(page);
  await page.goto("/classical-unstable/");
  await expect(page.locator("html")).toHaveAttribute("data-grid", "ready");
  const map = page.locator(".gridwrap.map");
  await map.scrollIntoViewIfNeeded();
  const now = () => page.evaluate(() => [scrollY, document.querySelector("#grid").style.transform]);
  const swipe = async (dy) => {
    const b = await map.boundingBox();
    const [x, y] = [b.x + b.width / 2, Math.min(Math.max(b.y + b.height / 2, 250), 600)];
    const touch = (type, touchPoints) => cdp.send("Input.dispatchTouchEvent", { type, touchPoints });
    await touch("touchStart", [{ x, y }]);
    for (let i = 1; i <= 10; i++) await touch("touchMove", [{ x, y: y + (dy * i) / 10 }]);
    await touch("touchEnd", []);
  };
  const [top, start] = await now();
  // down: the larger spheres come into view, the page stays
  await swipe(150);
  await expect.poll(async () => (await now())[1]).not.toBe(start);
  expect((await now())[0]).toBe(top);
  await swipe(-400);
  await expect.poll(async () => (await now())[1]).toBe(start);
  expect((await now())[0]).toBe(top);
  // up, at the bottom of the grid: the page
  await swipe(-150);
  await expect.poll(async () => (await now())[0]).toBeGreaterThan(top + 50);
  expect((await now())[1]).toBe(start);
  await ctx.close();
  const desk = await browser.newPage({ baseURL, viewport: { width: 1280, height: 700 } });
  await desk.goto("/classical-unstable/");
  await expect(desk.locator("html")).toHaveAttribute("data-grid", "ready");
  await desk.locator(".gridwrap.map").hover();
  const before = await desk.evaluate(() => scrollY);
  await desk.mouse.wheel(0, 200);
  await expect.poll(() => desk.evaluate(() => scrollY)).toBeGreaterThan(before);
  await desk.close();
});
