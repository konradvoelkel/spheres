// Phones, the keyboard and screen readers.
import { test, expect } from "@playwright/test";
import { watch } from "./common.mjs";

const PHONE = { viewport: { width: 375, height: 812 }, isMobile: true, hasTouch: true };

test("phone: the menu takes two rows, whole words stand in the columns, no page is wider than the screen", async ({ browser }) => {
  const ctx = await browser.newContext(PHONE);
  const page = await ctx.newPage();
  const rows = () => page.locator("header.site nav").evaluate((n) => new Set([...n.children].map((a) => a.offsetTop)).size);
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
  for (const path of ["/classical-unstable/", "/refs/", "/lean/", "/open/", "/classical-stable/f/hm_kappa_bar_192_periodic/"]) {
    await page.goto(path);
    if (path === "/classical-unstable/") await expect(page.locator("html")).toHaveAttribute("data-grid", "ready");
    const small = await page.evaluate(() => {
      for (const d of document.querySelectorAll("main details")) d.open = true;
      const high = (e) => {
        const more = getComputedStyle(e, "::after"); // a badge's area for the finger is larger than what is seen
        const [t, b] = more.position === "absolute" ? [parseFloat(more.top), parseFloat(more.bottom)] : [0, 0];
        return e.getBoundingClientRect().height - Math.min(0, t) - Math.min(0, b);
      };
      return [...document.querySelectorAll("header a, button, summary, nav.lcars a, a.badge, caption a, .map-caption a")]
        .filter((e) => e.checkVisibility() && !e.closest(".gridwrap") && high(e) < 23.9)
        .map((e) => `${e.localName}.${e.className} ${e.textContent.slice(0, 30)} ${high(e)}`);
    });
    expect([path, small.slice(0, 5)]).toEqual([path, []]);
  }
  await ctx.close();
});

test("the shadow at the edge of a wide table is as dark at its first row as in its middle", async ({ page }) => {
  await page.goto("/tables/");
  expect(await page.locator(".tablewrap").first().evaluate((n) => getComputedStyle(n).backgroundImage)).not.toContain("radial");
});
