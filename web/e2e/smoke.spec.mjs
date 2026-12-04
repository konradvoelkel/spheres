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

test("home lists every atlas", async ({ page, baseURL }) => {
  const w = watch(page, baseURL);
  await page.goto("/");
  await expect(page.locator("h1")).toHaveText("Atlas of Spheres");
  await expect(page.locator(".cards.atlases .card")).toHaveCount(7);
  expect(w.foreign).toEqual([]);
  expect(w.errors).toEqual([]);
});

test("motivic explorer: filters drive the URL, drawer opens and closes, picker keeps the view", async ({ page, baseURL }) => {
  const w = watch(page, baseURL);
  await page.goto("/motivic-unstable/");
  await expect(page.locator("#grid button.cell").first()).toBeVisible();
  expect(await page.locator("#grid button.cell").count()).toBeGreaterThan(10);
  await page.selectOption('select[name="base"]', "C");
  await page.check('input[name="level"][value="sections"]');
  await expect(page).toHaveURL(/\?base=C&level=sections$/);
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
  await expect(page).toHaveURL(/\/motivic-unstable\/s\/2-1\/\?base=C&level=sections$/);
  await expect(page.locator('#grid button.cell[aria-label*="a = 6, b = 4"]')).toContainText("Z/12");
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
