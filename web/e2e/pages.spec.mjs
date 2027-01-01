// The pages with text and lists: items, tables, spheres, stems, notes, maps, references, progress.
import { test, expect } from "@playwright/test";
import { readdirSync, readFileSync } from "node:fs";
import { join } from "node:path";
import { extractedWords, watch } from "./common.mjs";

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
  expect(essays.length).toBe(46); // and the history, which stands above the groups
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
  expect(html).not.toContain("/app.js");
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
  // the normal case: ✓, explained above the table
  await expect(row.locator(".badge.proved")).toHaveCount(0);
  await expect(row.locator('[title="proved in the literature, citation checked by Claude"]')).toHaveText("✓");
  await expect(page.locator("main")).toContainText(
    "✓ means: the value is proved in the literature, and Claude, an AI model, has read the cited statement.",
  );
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
  const row = page.locator("tr#pi-58");
  await expect(row).toContainText("unknown; nonzero (Ivanov–Mikhailov–Wu, Theorem 1); contains");
  await expect(row).toContainText(
    /contains Z\/435 = Z\/3\s*⊕\s*Z\/5\s*⊕\s*Z\/29 \(the bounds of 3 results together, see Sources\)/,
  );
  await expect(page.locator("tr#pi-50")).not.toContainText("nonzero — nonzero");
  await expect(page.locator("tr#pi-50")).not.toContainText("mod 8");
  // each prime's result is listed under Sources
  for (const p of [3, 5, 29]) await expect(page.locator(`#src-toda_1960_alpha_p${p}`)).toHaveCount(1);
  // the drawer: the combined bound under "Known", the bounds one by one, each with its source, under "All values here"
  await page.goto("/classical-unstable/#cell=2_58");
  const d = page.locator("#drawer");
  await expect(d).toBeVisible();
  const dd = (t) => d.locator("dt", { hasText: new RegExp(`^${t}$`) }).locator("xpath=following-sibling::dd[1]");
  await expect(dd("Known")).toContainText(/nonzero \(Ivanov–Mikhailov–Wu, Theorem 1\); contains Z\/435 = Z\/3\s*⊕/);
  await expect(dd("All values here").locator("li", { hasText: /^contains Z\/29 — / })).toHaveCount(1);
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
    const bad = cells.filter(
      ([all, inner]) => !/aria-label="[^"]+: [^"]+; [^"]+"/.test(all) || inner.includes("sr-only"),
    );
    expect(
      bad.map(([all]) => all.slice(0, 300)),
      p,
    ).toEqual([]);
  }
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
    "/new-results/",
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
    "/ext/c2/",
    "/ext/c2/tables/",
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

test("the real forms: 17 exceptional ones, with the homotopy groups of the maximal compact subgroup", async ({
  page,
  baseURL,
}) => {
  const w = watch(page, baseURL);
  await page.goto("/real-forms/");
  await expect(page.locator("#exceptional ~ .tablewrap").first().locator("tbody tr")).toHaveCount(17);
  // E8(8) has K = Spin(16)/(Z/2): pi_1 = Z/2, pi_7 = Z, pi_15 = Z + Z
  const e8 = page.locator("#type-8 + .tablewrap tbody tr");
  await expect(e8).toHaveCount(23);
  for (const [i, tex] of [
    [1, "Z/2"],
    [7, "Z"],
    [15, "Z^2"],
  ])
    expect(
      (
        await e8
          .nth(i - 1)
          .locator("td")
          .nth(1)
          .innerText()
      ).replace(/\s/g, ""),
    ).toBe(tex);
  await page.goto("/classical-exceptional/");
  await expect(page.locator('#real-forms ~ p a[href="/real-forms/"]').first()).toBeVisible();
  expect(w.errors).toEqual([]);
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
      const [cell, map] = ["#grid td.selected", ".gridwrap"].map((q) =>
        document.querySelector(q).getBoundingClientRect(),
      );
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
  // said once, above the table
  await expect(guesses.first()).not.toContainText("wild guess, not mathematics");
  await expect(page.locator("main")).toContainText("not mathematics");
  await expect(page.locator("table.open-cells tr:has(.badge.conjecture) .open-guess")).toHaveCount(0);
  await page.goto("/open/motivic-unstable/");
  // Konrad's first example, π_{2,2}(S^{3,2}) over Spec ℤ (guessed 0), was proved 0 on 2026-12-06 and left the list;
  // the degree beside it, π_{3,2}(S^{3,2}) over Spec ℤ, is still open and guessed from the stable stem
  await expect(page.locator('table.open-cells tr:has(a[href="/motivic-unstable/s/3-2/#cell=3.2_2.2"])')).toHaveCount(0);
  const row = page
    .locator('table.open-cells tr:has(a[href="/motivic-unstable/s/3-2/#cell=3.2_3.2"])')
    .filter({ has: page.locator(".open-guess") });
  // (π^s_0, not π^s_0.?, since a complete value ranks before one with an unknown part, 2026-12-06; shown as its group ℤ,
  // read from the classical stable atlas, SPEC §9.8)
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
    // with JavaScript: the first view loads the grid's first steps, their names hashed; / and its atlas share them
    const ctx = await browser.newContext({ baseURL });
    const page = await ctx.newPage();
    const w = watch(page, baseURL);
    const modules = [];
    page.on("request", (r) => {
      if (/\/assets\/data\/[^/]*$/.test(r.url())) modules.push(new URL(r.url()).pathname);
    });
    for (const p of ["/", "/classical-unstable/"]) {
      await page.goto(p);
      await expect(page.locator("html[data-grid=ready]")).toHaveCount(1);
      await expect(page.locator("#grid button.cell").first()).toBeVisible();
    }
    const grids = [...new Set(modules)].sort();
    expect(grids).toHaveLength(2);
    expect(grids[0]).toMatch(/^\/assets\/data\/classical-unstable-more\.[0-9a-f]{12}\.js$/);
    expect(grids[1]).toMatch(/^\/assets\/data\/classical-unstable\.[0-9a-f]{12}\.js$/);
    for (const [i, limit] of [2_500_000, 600_000].entries())
      expect((await (await request.get(grids[i])).body()).length, grids[i]).toBeLessThan(limit);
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
    expect(await np.locator("#grid a.cell").count()).toBeGreaterThan(80); // the corner of the home page
    await np.goto("/classical-unstable/");
    expect(await np.locator("#grid a.cell").count()).toBeGreaterThan(500);
    await np.goto("/");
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
    // ℤ view: π₇₀(S¹⁷) has only a 3-primary 0 and a rationalized 0; the cell is muted, the drawer says so
    await page.goto("/classical-unstable/#cell=17_70");
    const c70 = page.locator('#grid button.cell[aria-label^="i = 70, n = 17:"]');
    await expect(c70).toHaveClass(/partial/);
    await expect(c70).toHaveAttribute("aria-label", /not catalogued integrally; only 0/);
    await expect(dd("Value")).toHaveText("not catalogued integrally");
    await expect(dd("Localized value")).toContainText("3-complete value");
    await expect(dd("Status")).toHaveText("proved in the literature (the 3-complete value)");
    // the longer texts, of which the data keeps each once: the note on a localization, and the generators
    await page.goto("/classical-unstable/#cell=4_70");
    await expect(dd("Localized value")).toContainText("the groups tensored with");
    await page.goto("/classical-unstable/#cell=3_6");
    await expect(dd("Generators")).toContainText("at the prime 2");
    // the localization's note is typeset, not raw TeX
    await page.goto("/classical-unstable/?coef=Q#cell=17_70");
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
  // every atlas has a box on both pictures; the floors stand on /maps/ only, and as a file (SPEC §9.22)
  for (const picture of ["figure.concept-map", "figure.floor-map"])
    await expect(page.locator(`${picture} svg a.cm-node`)).toHaveCount(22);
  await expect(page.locator("figure.floor-map svg")).toContainText("with involution");
  for (const href of await page
    .locator("figure.concept-map a.cm-lab")
    .evaluateAll((as) => as.map((a) => a.getAttribute("href"))))
    if (href.startsWith("/maps/#")) await expect(page.locator(href.slice("/maps/".length))).toHaveCount(1);
  expect((await request.get("/assets/atlas-floors.svg")).ok()).toBe(true);
  await page.goto("/");
  await expect(page.locator("figure.floor-map")).toHaveCount(0);
  await expect(page.locator("figure.concept-map")).toHaveCount(1);
  // /open/: a table of the problems not settled; the settled ones on /open/solved/, their old anchors kept (Konrad, 2026-12-23)
  await page.goto("/open/");
  const unsettled = await page.locator("section.problem").count();
  expect(unsettled).toBeGreaterThan(0);
  await expect(page.locator("section.problem h3").locator(".badge.open_unknown, .badge.conditional")).toHaveCount(
    unsettled,
  );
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
  expect(await (await request.get("/classical-unstable/s/5/")).text()).toContain("a circle bundle over");
  expect(await (await request.get("/classical-unstable/s/6/")).text()).toContain("is it complex?");
  const s9 = await (await request.get("/classical-unstable/s/9/")).text();
  expect(s9).not.toContain('id="about-sphere"'); // no story yet
});

// A page per note and per map (SPEC §9.15): the list keeps a line with the old address, a rule's old address arrives on its map's page.
test("notes and maps: a page each, linked from a line; old addresses arrive", async ({ page, baseURL }) => {
  const w = watch(page, baseURL);
  await page.setViewportSize({ width: 1280, height: 800 });
  for (const [path, line, most] of [
    ["/notes/", (id) => id, 12.5], // one line for each note; 11.1 screens with 36 essays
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

test("the address of a family that two others replaced names both and keeps its data file (SPEC §9.15)", async ({
  page,
  request,
}) => {
  await page.goto("/motivic-unstable/f/pi1_s1_gm_open/");
  await expect(page).toHaveURL(/pi1_s1_gm_open/);
  for (const now of ["pi1_s1_gm_even", "pi1_s1_gm_odd"])
    await expect(page.locator(`main a[href="/motivic-unstable/f/${now}/"]`)).toHaveCount(1);
  const data = await (await request.get("/data/motivic-unstable/f/pi1_s1_gm_open.json")).json();
  expect(data.replaced_by.map((r) => r.id)).toEqual(["pi1_s1_gm_even", "pi1_s1_gm_odd"]);
});

test("the address of a table that another replaced leads there, with the cell (SPEC §9.15)", async ({
  page,
  baseURL,
}) => {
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

test("references, open groups and running times on pages of their own; the old addresses arrive (SPEC §9.15)", async ({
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
  // two preprints cited: the line is in the plural
  expect(await html("/motivic-unstable/f/pi1_s1_gm_odd/")).toContain(
    "are recent preprints; their proofs were not checked here.",
  );
  expect(await html("/motivic-unstable/e/pi_2_0_of_s_3_2/")).toContain(line);
  expect(await html("/classical-exceptional/t/g2_degree_25/")).not.toContain(line);
  expect(await html("/refs/")).toContain("recent preprint, proofs not checked here");
  // an article is not called a preprint
  const lundell = await html("/corrections/lundell_1992_sp_k12_group_at_2/");
  expect(lundell).toContain("The proofs in ");
  expect(lundell).not.toContain("recent preprint");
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
  await page.goto("/classical-exceptional/#cell=4_23");
  await page.waitForSelector("html[data-grid=ready]");
  await expect(page.locator("#grid")).toContainText("F₄");
  await expect(page.locator("#grid")).toContainText("G₂");
  const drawer = page.locator("#drawer");
  await expect(drawer).toContainText("i = 23, n = 4");
  await expect(drawer).not.toContainText("group = ");
  await page.goto("/classical-exceptional/t/mimura_1967_exceptional/");
  const rows = page.locator("table.values-matrix tbody th[scope=row]");
  await expect(rows).toHaveText(["G₂", "F₄"]);
  await page.goto("/classical-so/t/kachi_mukai_2000_so/");
  await expect(rows.first()).toHaveText("SO(10)");
});

test("the counts of the classical unstable atlas agree on the home page and on its own (SPEC §5.5)", async ({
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

test("pages claim no more than the data (SPEC §5.5)", async ({ page }) => {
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
  for (const path of ["/classical-exceptional/t/f4_degree_23/", "/c2-stable/e/c2_stable_pi_15_8/"]) {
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

test("an open group with a settled bound says both (SPEC §5.2)", async ({ page }) => {
  await page.goto("/classical-stable/e/classical_stable_pi_95_two_primary_order/");
  await expect(page.locator(".answer")).toContainText("open; order concluded here: 2-primary torsion of order");
  await expect(page.locator("main .badge.open_unknown").first()).toHaveText("group open");
  await expect(page.locator("main .badge.own").first()).toHaveText("order concluded here");
  await page.goto("/classical-unstable/t/baer_orders_stems_33_50/");
  await expect(page.locator(".answer")).toContainText("open; order bounds proved");
  await expect(page.locator("main .badge.own")).toHaveCount(0);
  await page.goto("/classical-stable/?base=two_primary#cell=_.95");
  const status = page.locator("#drawer dt", { hasText: /^Status$/ }).locator("xpath=following-sibling::dd[1]");
  await expect(status).toContainText("open / unknown; its order is concluded here from the sources cited");
});

test("the page of a stem has the same stem over ℂ, over ℝ and with C₂, by weight", async ({ page }) => {
  await page.goto("/classical-stable/stem/3/");
  const rows = page.locator("#other-theories ~ .tablewrap").first().locator("tbody tr");
  await expect(rows).toHaveCount(4); // the weights 0 to 3, all different
  await expect(rows.last().locator("td")).toHaveCount(3);
  await expect(rows.first().locator("td a").first()).toHaveAttribute("href", /^\/motivic-stable\/#cell=/);
  await page.goto("/classical-stable/stem/60/"); // equal weights in one row, and where the grids end
  await expect(page.locator("#other-theories ~ .tablewrap").first()).toContainText("1 to 26");
  await expect(page.locator("#other-theories + p")).toContainText("The grids end at weight 26");
});

test("the statement on AI: signed and dated, linked from three pages, in no menu (Konrad, 2026-12-29)", async ({
  page,
}) => {
  await page.goto("/about/ai/");
  await expect(page.locator("h1")).toHaveText("On AI and the atlas");
  await expect(page.locator("main")).toContainText("Konrad Völkel, 29 December 2026");
  await expect(page.locator('nav[aria-label="Main"] a[aria-current="page"]')).toHaveText("About");
  for (const path of ["/about/", "/new-results/", "/impressum/"]) {
    await page.goto(path);
    await expect(page.locator('a[href="/about/ai/"]'), path).toHaveCount(1);
  }
});
