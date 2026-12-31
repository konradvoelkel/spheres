// The Ext pages, and the stems and spheres with their generators.
import { test, expect } from "@playwright/test";
import { watch } from "./common.mjs";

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
  await expect(page.locator("#gaps")).toHaveCount(0); // every cell over ℂ in these stems has a value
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

test("over ℂ to stem 40: differentials, hidden extensions, and the groups they give", async ({ page, baseURL }) => {
  const w = watch(page, baseURL);
  await page.goto("/ext/motivic-c/");
  await expect(page.locator("svg.ext-chart .d2")).toHaveCount(1); // in the chart to stem 30 alone
  await expect(page.locator("svg.ext-chart .d3")).toHaveCount(1);
  await expect(page.locator("#printed-differentials ~ .tablewrap").first().locator("tbody tr")).toHaveCount(30);
  await expect(page.locator("#hidden ~ .tablewrap").first().locator("tbody tr")).toHaveCount(25);
  await page
    .locator("#printed-differentials ~ .tablewrap")
    .first()
    .getByRole("link", { name: "h₄", exact: true })
    .click();
  await expect(page.locator("#c-15-1-8")).toBeInViewport();
  await expect(page.locator("#c-15-1-8")).toContainText("d₂ = h₀h₃²");
  await expect(page.locator("#c-14-5-8")).toContainText("hit by d₃ of h₀h₄");
  await expect(page.locator("#c-14-4-8")).toContainText("survives");
  await expect(page.locator("#c-29-9-17")).toContainText("survives; τ times it is hit by d₃ of Δh₂²");
  await expect(page.locator("#c-31-8-18")).toContainText("d₃(τd₀e₀) = Pc₀d₀, d₄(τ²d₀e₀ + h₀⁷h₅) = P²d₀");
  await expect(page.locator("#c-31-5-17")).toContainText("survives");
  await expect(page.locator("#e-infinity ~ .tablewrap").first().locator("tbody tr").nth(14)).toContainText(
    "w ≤ 8: ℤ/32 ⊕ ℤ/2",
  );
  await expect(page.locator("#e-infinity ~ .tablewrap").first().locator("tbody tr").nth(22)).toContainText(
    "w = 14: ℤ/8",
  );
  const data = await (await page.request.get("/data/ext/motivic-c-adams-2.json")).json();
  expect(data.differentials.length).toBe(30);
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
    expect(await page.evaluate(() => document.documentElement.scrollWidth - innerWidth), String(p)).toBeLessThanOrEqual(
      0,
    );
    const ids = await page.locator("main [id]").evaluateAll((es) => es.map((e) => e.id));
    const links = await page
      .locator('main a[href^="#"]')
      .evaluateAll((es) => es.map((e) => e.getAttribute("href").slice(1)));
    expect(
      links.filter((x) => !ids.includes(x)),
      String(p),
    ).toEqual([]);
  }
  expect(w.errors).toEqual([]);
});

test("over ℝ: ten printed tables and what follows from them, with the power of ρ written, and no scrolling sideways on a phone", async ({
  page,
  baseURL,
}) => {
  const w = watch(page, baseURL);
  await page.goto("/ext/motivic-r/");
  // ten printed ones, d₂ and d₃ on all classes, the groups, and the last page in the coweights 4 to 11
  await expect(page.locator("main table")).toHaveCount(21);
  await expect(page.locator("#groups + p")).toContainText("nobody has refereed it");
  const group = page.locator('main td a[href$="cell=_.18.10"]');
  await expect(group).toHaveText("ℤ/8 ⊕ ℤ/2"); // coweight 8, as in the item r_stems_adams_8_11
  await expect(page.locator("#d2 + div tbody tr").filter({ hasText: "(15, 1, 8)" }).locator("td").first()).toHaveText(
    "h₀h₃²",
  );
  await page.locator("#d2 + div tbody a").first().click();
  await expect(page).toHaveURL(/\/ext\/motivic-r\/classes\/#r7-14-3$/);
  await expect(page.locator(":target")).toHaveCount(1);
  await page.goto("/ext/motivic-r/");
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

test("Ext over C₂: charts and lists of the negative cone, the counts link the groups, the Adams spectral sequence, the printed tables", async ({
  page,
  baseURL,
}) => {
  const w = watch(page, baseURL);
  await page.goto("/ext/c2/");
  await expect(page.locator("main svg.ext-chart[viewBox]")).toHaveCount(22);
  const hrefs = await page.locator(".ext-chart a").evaluateAll((as) => as.map((a) => a.getAttribute("href").slice(1)));
  const ids = new Set(await page.locator("main [id]").evaluateAll((es) => es.map((e) => e.id)));
  expect(hrefs.length).toBeGreaterThan(700);
  expect(hrefs.filter((x) => !ids.has(x))).toEqual([]);
  await expect(page.locator('main nav.subnav [aria-current="page"]')).toHaveText("Over C₂");
  // the printed tables on their own page; an old anchor leads to the line that links it
  await expect(page.locator('[id="table-9.1"] a')).toHaveAttribute("href", "/ext/c2/tables/#table-9.1");
  await page.goto("/ext/c2/tables/");
  await expect(page.locator('[id="table-9.1"] ~ .tablewrap').first().locator("tbody tr")).toHaveCount(28);
  await page.goto("/ext/c2/");
  // stem 15 in coweight 1: twelve classes of the negative cone, none over ℝ, and a link to the cell of the atlas
  const cell = page.locator("#counts-negative + .tablewrap tbody tr").nth(15).locator("td").last();
  await expect(cell).toHaveText("0 + 12");
  await expect(cell.locator("a")).toHaveAttribute("href", /#cell=/);
  // the Adams spectral sequence: a differential, and the group at (18,16), which entered the atlas from here
  await expect(page.locator("#differentials ~ details").first().locator("tbody tr")).toHaveCount(5);
  const group = page.locator("#groups ~ .tablewrap").first().locator("tbody tr").nth(17).locator("td").nth(3);
  await expect(group).toHaveText("(ℤ/8)² ⊕ (ℤ/2)²");
  await expect(group.locator("a")).toHaveAttribute("href", /#cell=/);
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
  await expect(page.locator("main")).toContainText(
    "Beyond that range, and for products, differentials and algnov, nothing is.",
  );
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
  await expect(page.locator("main p.lede")).toContainText("With our own unrefereed conclusions it is stem 95");
  await expect(page.locator("#edge + p")).toContainText("From stem 95 on the atlas mostly has only orders and bounds");
  await expect(page.locator("#edge + p")).toContainText("has exactly 2¹⁶ elements");
  expect(stems.rows[0][0]).toBe(91);
  await page.setViewportSize({ width: 390, height: 844 });
  expect(await page.evaluate(() => document.documentElement.scrollWidth - innerWidth)).toBeLessThanOrEqual(0);
  for (const path of ["/classical-stable/", "/classical-stable/stem/85/", "/open/"]) {
    await page.goto(path);
    await expect(page.locator('main a[href="/first-unknown-stable-stem/"]'), path).toHaveCount(1);
  }
  expect(w.errors).toEqual([]);
});

test("the new results: a summary by area, the lists folded, and links to it", async ({ page, baseURL }) => {
  const w = watch(page, baseURL);
  await page.goto("/new-results/");
  await expect(page.locator("h1")).toHaveText("New results");
  await expect(page.locator("#in-short + ul > li")).toHaveCount(9);
  const caveat = page.locator("h1 + .caveat"); // before anything else (Konrad, 2026-12-27)
  await expect(caveat).toContainText("This is not refereed work.");
  await expect(caveat).toContainText("We make no claim of originality.");
  await expect(page.locator('main table a[href="/classical-stable/stem/85/"]')).toHaveCount(1);
  // app.js turns the folded lines into buttons
  const entry = page.locator('#list-stems a[href="/classical-stable/e/classical_stable_pi_85/"]');
  await expect(entry).toBeHidden();
  await page.getByRole("button", { name: "The entries: The stable stems" }).click();
  await expect(entry).toBeVisible();
  await page.setViewportSize({ width: 390, height: 844 });
  expect(await page.evaluate(() => document.documentElement.scrollWidth - innerWidth)).toBeLessThanOrEqual(0);
  for (const [path, links] of [
    ["/", 1],
    ["/about/", 1],
    ["/first-unknown-stable-stem/", 1],
  ]) {
    await page.goto(path);
    await expect(page.locator('main a[href^="/new-results/"]:not(nav a)'), path).toHaveCount(links);
  }
  // on /news/ once in the introduction, before the first release, and in the entries that name it
  await page.goto("/news/");
  const news = 'a[href^="/new-results/"]';
  await expect(page.locator(`main p:not(h2 ~ p) ${news}`)).toHaveCount(1);
  await expect(page.locator(`main h2 ~ p ${news}`).first()).toBeAttached();
  expect(w.errors).toEqual([]);
});

test("the orders of the stable stems: one line to copy, a row per known stem, linked from the atlas", async ({
  page,
}) => {
  await page.goto("/orders-of-stable-stems/");
  await expect(page.locator("main pre code")).toContainText(/^2, 2, 24, 1, 1, 2, 240, 4, 8, 6, 504,/);
  const row = (k) =>
    page.locator("table.groups tbody tr").filter({ has: page.locator(`th a[href="/classical-stable/stem/${k}/"]`) });
  await expect(row(11).locator("td").nth(1)).toHaveText("2³ · 3² · 7");
  await expect(row(93).locator("td").first()).toContainText("*"); // concluded by the atlas
  await expect(row(95)).toHaveCount(0); // no group
  await page.setViewportSize({ width: 390, height: 844 });
  expect(await page.evaluate(() => document.documentElement.scrollWidth - innerWidth)).toBeLessThanOrEqual(0);
  await page.goto("/classical-stable/");
  await expect(page.locator('main a[href="/orders-of-stable-stems/"]')).toHaveCount(1);
});

test("the groups of homotopy spheres: a row per dimension, bounds where the stem is open, linked from stems and atlas", async ({
  page,
}) => {
  await page.goto("/groups-of-homotopy-spheres/");
  await expect(page.locator("tr[id^='n-']")).toHaveCount(126);
  const cell = (n, i) => page.locator(`#n-${n} td`).nth(i);
  await expect(cell(7, 2)).toHaveText("28");
  await expect(cell(8, 2)).toHaveText("2");
  await expect(cell(23, 2)).toContainText("· 48");
  await expect(cell(94, 2)).toContainText("*"); // rests on a stem that the atlas concluded
  await expect(cell(126, 2)).toContainText("to"); // bounded
  await page.setViewportSize({ width: 390, height: 844 });
  expect(await page.evaluate(() => document.documentElement.scrollWidth - innerWidth)).toBeLessThanOrEqual(0);
  await page.goto("/classical-stable/stem/8/");
  await expect(page.locator('main a[href="/groups-of-homotopy-spheres/#n-8"]')).toHaveCount(1);
  await page.goto("/classical-stable/");
  await expect(page.locator('main a[href="/groups-of-homotopy-spheres/"]')).toHaveCount(1);
});

test("the page of a stable stem to 60 names its generators and products (SPEC §6.4)", async ({ page }) => {
  await page.goto("/classical-stable/stem/20/");
  const rows = page.locator("table.elements tbody tr");
  await expect(rows).toHaveCount(2);
  await expect(rows.first().locator("td").first()).toHaveText("8");
  await expect(rows.first().locator("td").nth(1)).toHaveText("tmf"); // the unit map does not kill κ̄
  await expect(page.locator("#seen-by")).toContainText("or that we do not know");
  await rows.first().locator("a").first().click();
  await expect(page).toHaveURL(/\/ext\/classical\/#/);
  await expect(page.locator(":target")).toHaveCount(1);
  await page.goto("/classical-stable/stem/4/"); // zero: nothing to name
  await expect(page.locator("#seen-by")).toHaveCount(0);
  await page.goto("/classical-stable/stem/9/"); // μ is seen by both
  await expect(page.locator("table.elements td", { hasText: /^ko, tmf$/ })).toHaveCount(1);
  await page.goto("/classical-stable/stem/4/");
  await expect(page.locator("#generators")).toHaveCount(0);
  await page.goto("/classical-stable/stem/61/"); // beyond the table
  await expect(page.locator("#generators")).toHaveCount(0);
});

test("the drawer gives the order of the 2-primary part on the integral base too (SPEC §3.5)", async ({ page }) => {
  const dd = page.locator("#drawer dt", { hasText: /^Known$/ }).locator("xpath=following-sibling::dd[1]");
  await page.goto("/classical-unstable/#cell=4_48"); // after Baer; the integral base has the 5-primary part only
  await expect(dd).toContainText("2-primary torsion of order between");
  await expect(dd.locator('a[href*="baer_orders_stems_33_50"]')).toBeVisible();
  // ... which our own argument narrows: that order first, both with their source
  await expect(dd.locator("a").first()).toHaveAttribute("href", /baer_orders_narrowed_stems_36_50/);
  await expect(dd).toContainText("; concluded here)");
  await page.goto("/classical-unstable/?base=two_primary#cell=4_48");
  await expect(dd).toContainText("by counting in the isomorphism with");
  await expect(dd).toHaveCount(1); // once, on its own base
  const row = (name) => page.locator("#drawer dt", { hasText: name }).locator("xpath=following-sibling::dd[1]");
  await expect(row(/^Status$/)).toContainText("the bounds on its order are concluded here");
  await expect(row(/^All values here$/)).toContainText("2-primary torsion of order between");
  await page.goto("/classical-unstable/?base=two_primary#cell=13_61"); // narrowed to one order
  await expect(row(/^Status$/)).toContainText("its order is concluded here");
  await page.goto("/classical-unstable/#cell=8_15"); // a whole group: nothing to add
  await expect(page.locator("#drawer")).toBeVisible();
  await expect(dd).toHaveCount(0);
});

test("the page of a sphere names Toda's generators at 2, and so does the drawer (SPEC §6.5)", async ({ page }) => {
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

test("the drawer of a cell over ℂ names its generators, multiples by τ included", async ({ page }) => {
  await page.goto("/motivic-stable/#cell=_.29.17");
  const row = page.locator("dialog[open], #drawer").getByText("for the group completed at 2");
  await expect(row).toBeVisible();
  await expect(row).toContainText("(order 2)");
  await expect(row).toContainText("τ"); // τν²{h₂g}, which realizes to 0 and is not killed by τ
});
