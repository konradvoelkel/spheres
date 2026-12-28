// Phones, the keyboard and screen readers.
import { test, expect } from "@playwright/test";
import { forEachPage, watch } from "./common.mjs";

const PHONE = { viewport: { width: 375, height: 812 }, isMobile: true, hasTouch: true };

test("phone: the menu takes two rows, whole words stand in the columns, no page is wider than the screen", async ({
  browser,
}) => {
  const ctx = await browser.newContext(PHONE);
  const page = await ctx.newPage();
  const rows = () =>
    page.locator("header.site nav").evaluate((n) => new Set([...n.children].map((a) => a.offsetTop)).size);
  for (const path of ["/tools/speed/", "/corrections/", "/tables/", "/maps/", "/motivic-unstable/", "/c2-sp/"]) {
    await page.goto(path);
    await page.evaluate(() => document.fonts.ready);
    expect([path, await rows()]).toEqual([path, 2]);
    expect([path, await page.evaluate(() => document.documentElement.scrollWidth)]).toEqual([path, 375]);
    const broken = await page.evaluate(() => {
      for (const d of document.querySelectorAll("main details")) d.open = true;
      const found = [];
      for (const cell of document.querySelectorAll(".tablewrap thead th, .tablewrap td:first-child")) {
        const walk = document.createTreeWalker(cell, NodeFilter.SHOW_TEXT);
        for (let n = walk.nextNode(); n; n = walk.nextNode()) {
          if (n.parentElement.closest("code, .katex")) continue;
          for (const m of n.data.matchAll(/\p{L}{3,}|\d[\d.]*/gu)) {
            const r = document.createRange();
            r.setStart(n, m.index);
            r.setEnd(n, m.index + m[0].length);
            if (new Set([...r.getClientRects()].map((x) => Math.round(x.top))).size > 1) found.push(m[0]);
          }
        }
      }
      return found;
    });
    expect([path, broken.slice(0, 5)]).toEqual([path, []]);
  }
  for (const width of [360, 390, 430]) {
    await page.setViewportSize({ width, height: 812 });
    expect([width, await rows()]).toEqual([width, 2]);
  }
  await ctx.close();
});

test("phone: what can be pressed is 24 px high (WCAG 2.2, 2.5.8), links in running text aside", async ({ browser }) => {
  const ctx = await browser.newContext(PHONE);
  const page = await ctx.newPage();
  for (const path of [
    "/classical-unstable/",
    "/refs/",
    "/lean/",
    "/open/",
    "/classical-stable/f/hm_kappa_bar_192_periodic/",
  ]) {
    await page.goto(path);
    if (path === "/classical-unstable/") await expect(page.locator("html")).toHaveAttribute("data-grid", "ready");
    const small = await page.evaluate(() => {
      for (const d of document.querySelectorAll("main details")) d.open = true;
      const high = (e) => {
        const more = getComputedStyle(e, "::after"); // a badge's area for the finger is larger than what is seen
        const [t, b] = more.position === "absolute" ? [parseFloat(more.top), parseFloat(more.bottom)] : [0, 0];
        return e.getBoundingClientRect().height - Math.min(0, t) - Math.min(0, b);
      };
      return [
        ...document.querySelectorAll("header a, button, summary, nav.lcars a, a.badge, caption a, .map-caption a"),
      ]
        .filter((e) => e.checkVisibility() && !e.closest(".gridwrap") && high(e) < 23.9)
        .map((e) => `${e.localName}.${e.className} ${e.textContent.slice(0, 30)} ${high(e)}`);
    });
    expect([path, small.slice(0, 5)]).toEqual([path, []]);
  }
  await ctx.close();
});

test("phone: the boxes and labels of the two pictures of the atlases are 24 px high, and none lies on another", async ({
  browser,
}) => {
  const ctx = await browser.newContext(PHONE);
  const page = await ctx.newPage();
  await page.goto("/maps/");
  for (const picture of ["concept-map", "floor-map"]) {
    const faults = await page.locator(`figure.${picture} svg`).evaluate((svg) => {
      const areas = [...svg.querySelectorAll("a")].map((a) => ({
        name: a.textContent,
        box: a.querySelector("rect").getBoundingClientRect(),
      }));
      const low = areas.filter(({ box }) => box.height < 24).map(({ name }) => `${name}: too low`);
      const over = areas.flatMap((a, i) =>
        areas
          .slice(i + 1)
          .filter(
            (b) =>
              Math.min(a.box.right, b.box.right) - Math.max(a.box.left, b.box.left) > 1 &&
              Math.min(a.box.bottom, b.box.bottom) - Math.max(a.box.top, b.box.top) > 1,
          )
          .map((b) => `${a.name} on ${b.name}`),
      );
      return [areas.length > 20 ? "" : "no areas", ...low, ...over].filter(Boolean);
    });
    expect([picture, faults]).toEqual([picture, []]);
  }
  await ctx.close();
});

test("the shadow at the edge of a wide table is as dark at its first row as in its middle", async ({ page }) => {
  await page.goto("/tables/");
  expect(
    await page
      .locator(".tablewrap")
      .first()
      .evaluate((n) => getComputedStyle(n).backgroundImage),
  ).not.toContain("radial");
});

test("a box that scrolls sideways is a stop for the Tab key, and only while it scrolls", async ({ page }) => {
  await page.setViewportSize({ width: 375, height: 800 });
  await page.goto("/tables/");
  const table = page.locator(".tablewrap").first();
  await expect(table).toHaveAttribute("tabindex", "0");
  await expect(table).toHaveAttribute("role", "group");
  await table.focus();
  await page.keyboard.press("ArrowRight");
  await expect.poll(() => table.evaluate((n) => n.scrollLeft)).toBeGreaterThan(0);
  await page.setViewportSize({ width: 1280, height: 800 });
  await expect(table).not.toHaveAttribute("tabindex");
  await page.setViewportSize({ width: 375, height: 800 });
  await page.goto("/classical-stable/f/hm_kappa_bar_192_periodic/");
  const boxes = page.locator("main :is(pre, .katex-display, .value)");
  await expect
    .poll(() =>
      boxes.evaluateAll((bs) => bs.filter((b) => b.scrollWidth > b.clientWidth + 1 !== (b.tabIndex === 0)).length),
    )
    .toBe(0);
  expect(await boxes.evaluateAll((bs) => bs.filter((b) => b.tabIndex === 0).length)).toBeGreaterThan(0);
});

test("a verification badge says what was checked, and when, without a mouse", async ({ page, baseURL }) => {
  const { errors } = watch(page, baseURL);
  await page.goto("/classical-unstable/t/toda_unstable_table/");
  const badge = page.locator("button.badge.citation_checked").first();
  const says = page.locator("#badge-says");
  await badge.focus();
  await page.keyboard.press("Enter");
  await expect(says).toBeVisible();
  await expect(says).toHaveText(/^citation checked by claude.* on \d{4}-\d{2}-\d{2}\./);
  await expect(badge).toHaveAttribute("aria-expanded", "true");
  await page.keyboard.press("Escape");
  await expect(says).toBeHidden();
  await expect(badge).toBeFocused();
  await badge.click();
  await page.mouse.wheel(0, 60); // it moves with its badge
  await page.waitForTimeout(300);
  await expect(says).toBeInViewport({ ratio: 1 });
  await page.locator("h1").click();
  await expect(says).toBeHidden();
  // in the drawer Escape closes the text first, then the drawer
  await page.goto("/classical-stable/#cell=_.3");
  const drawer = page.locator("#drawer");
  await drawer.locator("button.badge:visible").first().click();
  await expect(says).toBeVisible();
  await page.keyboard.press("Escape");
  await expect(says).toBeHidden();
  await expect(drawer).toBeVisible();
  // a note's line opens the note; its badge stands once more at the end
  const note = drawer.locator("details.note").first();
  await note.locator("summary").click();
  await expect(note.locator("summary button")).toHaveCount(0);
  await note.locator("button.badge").click();
  await expect(says).toHaveText(/checked/);
  expect(errors).toEqual([]);
});

test("narrow screen: with the drawer open the Tab key stays off the page under it", async ({ page }) => {
  await page.setViewportSize({ width: 375, height: 800 });
  await page.goto("/classical-stable/");
  await expect(page.locator("html")).toHaveAttribute("data-grid", "ready");
  const cell = page.locator("#grid button.cell").nth(3);
  await cell.click();
  const drawer = page.locator("#drawer");
  await expect(drawer).toBeVisible();
  const where = () =>
    page.evaluate(() => {
      const e = document.activeElement;
      return e === document.body ? "none" : e.closest("#drawer") ? "drawer" : e.outerHTML.slice(0, 80);
    });
  for (const key of ["Shift+Tab", "Shift+Tab", "Shift+Tab", "Tab", "Tab"]) {
    await page.keyboard.press(key);
    expect(["none", "drawer"]).toContain(await where());
  }
  await page.setViewportSize({ width: 1280, height: 800 }); // beside the grid it covers nothing that matters
  await expect(page.locator("[inert]")).toHaveCount(0);
  await page.setViewportSize({ width: 375, height: 800 });
  await expect(page.locator("header.site")).toHaveAttribute("inert");
  await page.keyboard.press("Escape");
  await expect(drawer).toBeHidden();
  await expect(page.locator("[inert]")).toHaveCount(0);
  await expect(page.locator("td.selected button")).toBeFocused();
});

test("no heading skips a level", async ({ request }) => {
  const map = await (await request.get("/sitemap.xml")).text();
  const paths = [...map.matchAll(/<loc>https?:\/\/[^/]+([^<]*)<\/loc>/g)].map((m) => m[1]);
  expect(paths.length).toBeGreaterThan(500);
  const jumps = [];
  await forEachPage(paths, async (path) => {
    const html = (await (await request.get(path)).text()).replace(/<template[\s\S]*?<\/template>/g, "");
    const levels = [...html.matchAll(/<h([1-6])[\s>]/g)].map((m) => Number(m[1]));
    if (levels.some((h, i) => h > (levels[i - 1] ?? 0) + 1)) jumps.push([path, levels.slice(0, 8).join("")]);
  });
  expect(jumps).toEqual([]);
});

test("forced colours: marks, bars and pictures keep their colours, the page shown is marked by a line", async ({
  page,
}) => {
  await page.emulateMedia({ forcedColors: "active" });
  await page.goto("/progress/");
  const style = (selector, key) =>
    page
      .locator(selector)
      .first()
      .evaluate((n, k) => getComputedStyle(n)[k], key);
  const ground = await style("body", "backgroundColor");
  expect(await style(".pg-legend i.pg-whole", "backgroundColor")).not.toBe(ground);
  await page.goto("/classical-unstable/");
  await expect(page.locator("html")).toHaveAttribute("data-grid", "ready");
  await page.getByRole("button", { name: "Whole grid" }).click();
  await expect(page.locator(".gridwrap.map.far")).toHaveCount(1);
  const mark = (status) => style(`.map-key .cell[data-status="${status}"]`, "backgroundColor");
  expect(await mark("proved")).not.toBe(await mark("open_unknown"));
  expect(await style('header.site a[aria-current="page"]', "outlineStyle")).toBe("solid");
});
