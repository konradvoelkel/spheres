import { test, expect } from "@playwright/test";
import { readFileSync } from "node:fs";

const OWN = (u, base) => new URL(u).host === new URL(base).host;

test("explorer renders, filters drive the URL, drawer opens and closes", async ({ page, baseURL }) => {
  const foreign = [];
  const errors = [];
  page.on("request", (r) => { if (!OWN(r.url(), baseURL)) foreign.push(r.url()); });
  page.on("pageerror", (e) => errors.push(String(e)));
  page.on("console", (m) => { if (m.type() === "error") errors.push(m.text()); });
  await page.goto("/");
  await expect(page.locator("#grid button.cell").first()).toBeVisible();
  const n = await page.locator("#grid button.cell").count();
  expect(n).toBeGreaterThan(10);
  await page.selectOption('select[name="base"]', "C");
  await page.check('input[name="level"][value="sections"]');
  await expect(page).toHaveURL(/\?base=C&level=sections$/);
  const z12 = page.locator('#grid button.cell[aria-label^="pi_{6,4}"]');
  await expect(z12).toContainText("Z/12");
  await z12.click();
  await expect(page.locator("#drawer")).toBeVisible();
  await expect(page.locator("#drawer")).toContainText("Thm 7.4");
  await page.keyboard.press("Escape");
  await expect(page.locator("#drawer")).toBeHidden();
  await page.locator("details.spheres > summary").click();
  await page.locator('a[data-path="/s/2-1/"]').click();
  await expect(page).toHaveURL(/\/s\/2-1\/\?base=C&level=sections$/);
  await expect(page.locator('#grid button.cell[aria-label^="pi_{6,4}"]')).toContainText("Z/12");
  expect(foreign, "third-party requests").toEqual([]);
  expect(errors).toEqual([]);
});

test("entry pages work without JavaScript", async ({ browser }) => {
  const ctx = await browser.newContext({ javaScriptEnabled: false });
  const page = await ctx.newPage();
  await page.goto("/e/pi_3_2_of_s_2_1/");
  await expect(page.locator("h1")).toContainText("Hopf");
  await expect(page.locator(".value .katex")).toBeVisible();
  await expect(page.locator(".card").first()).toContainText("Complex realization");
  await page.goto("/");
  await expect(page.locator("#grid a.cell").first()).toBeVisible();
  await expect(page.locator("#controls")).toBeHidden();
  await ctx.close();
});

test("every page in the sitemap is HTML with one h1", async ({ request, baseURL }) => {
  const xml = readFileSync("dist/sitemap.xml", "utf8");
  const paths = [...xml.matchAll(/<loc>[^<]*?(\/[^<]*)<\/loc>/g)].map((m) => new URL(m[1], baseURL).pathname);
  expect(paths.length).toBeGreaterThan(50);
  for (const p of paths) {
    const r = await request.get(p);
    expect(r.status(), p).toBe(200);
    expect(r.headers()["content-type"], p).toContain("text/html");
    const body = await r.text();
    expect((body.match(/<h1[ >]/g) || []).length, p).toBe(1);
  }
});
