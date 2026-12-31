// The look: fonts, frame, light and dark, widths, folded lists.
import { test, expect } from "@playwright/test";
import { FIRST_SCREEN, ONLY_CHROMIUM, watch } from "./common.mjs";

// SEO audit 2026-12-07, fix 11: KaTeX's stylesheet as served lets formulas show in a fallback font while theirs loads.
test("KaTeX's fonts: font-display swap, never block", async ({ request }) => {
  const html = await (await request.get("/ext/")).text();
  const css = await (await request.get(/href="([^"]*katex\.min\.css)"/.exec(html)[1])).text();
  expect(css).toContain("@font-face");
  expect(css.match(/font-display:\s*swap/g)?.length).toBe(css.match(/@font-face/g).length);
  expect(css).not.toMatch(/font-display:\s*block/);
});

test("no page preloads more than three fonts", async ({ request }) => {
  for (const path of ["/", "/classical-unstable/", "/ext/", "/about/"]) {
    const html = await (await request.get(path)).text();
    const fonts = html.match(/<link rel="preload"[^>]*as="font"/g) ?? [];
    expect(fonts.length, path).toBeGreaterThanOrEqual(2);
    expect(fonts.length, path).toBeLessThanOrEqual(3);
  }
});

// The site ships its text font (web/assets/fonts/), so that line breaks do not depend on the reader's system: four runs of
// GitHub's checks failed on 2026-12-17 because DejaVu Sans is wider than Noto Sans.
test("the text is set in the site's own font, signs and marks too", async ({ page, browserName }) => {
  test.skip(browserName !== "chromium", ONLY_CHROMIUM);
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

test("tables on a phone: the first column stays in view, and no card table scrolls sideways", async ({ browser }) => {
  const ctx = await browser.newContext({ viewport: { width: 390, height: 844 } });
  const page = await ctx.newPage();
  for (const path of ["/how-known/", "/conventions/", "/tools/speed/", "/open/", "/classical-unstable/s/12/"]) {
    await page.goto(path);
    const bad = await page.evaluate(() =>
      [...document.querySelectorAll(".tablewrap")].flatMap((w) => {
        if (w.scrollWidth <= w.clientWidth + 1) return [];
        w.scrollLeft = w.scrollWidth;
        const cell = w.querySelector("tbody > tr > :first-child:not([colspan])");
        const table = w.querySelector("table");
        if (getComputedStyle(table).display === "block") return ["cards scroll: " + table.className];
        if (!cell) return [];
        const x = cell.getBoundingClientRect().left - w.getBoundingClientRect().left;
        return Math.abs(x) < 2 ? [] : [`first column gone: ${table.className} ${Math.round(x)}`];
      }),
    );
    expect([path, bad]).toEqual([path, []]);
  }
  await ctx.close();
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

// Long lists as lines that open, with the sections beside them (SPEC §9.14).
for (const area of [
  "ext",
  "open",
  "lean",
  "tools",
  "techniques",
  "notes",
  "corrections",
  "refs",
  "contribute",
  "about",
])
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
        for (
          let e = document.querySelector("main h1").nextElementSibling;
          e && !e.matches("h2, section");
          e = e.nextElementSibling
        )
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
  // an anchor that cannot be decoded names nothing, and the page works all the same
  await page.goto("/maps/c2_stable_realization/?again#100%");
  await page.getByRole("button", { name: "Open all" }).click();
  await expect(page.locator(".row.open")).toHaveCount(n);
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
      ["/new-results/", "About", "New results"],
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
