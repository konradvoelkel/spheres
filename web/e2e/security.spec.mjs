// Trusted Types and security.txt (SPEC §12.3). service/dev.py sends the live site's Content-Security-Policy with every answer, so
// the other tests run under it as well: a violation is an error in Chromium's console, and theirs must be empty. Here the
// browser is asked itself, which also hears a policy that only reports: run it on the live site before the server enforces it.
import { test, expect } from "@playwright/test";
import { LIVE, watch } from "./common.mjs";

/** Collects the violations of any page, from its first script on. */
async function violations(page) {
  const seen = [];
  await page.exposeFunction("sayViolation", (text) => seen.push(text));
  await page.addInitScript(() =>
    addEventListener("securitypolicyviolation", (ev) =>
      window.sayViolation(`${location.pathname}: ${ev.effectiveDirective} (${ev.disposition}) ${ev.sample}`),
    ),
  );
  return seen;
}

test("no part of the site breaks the Content-Security-Policy", async ({ page, baseURL }) => {
  test.slow(); // a tour of the whole site
  const w = watch(page, baseURL);
  const seen = await violations(page);
  const ready = () => page.waitForSelector('html[data-grid="ready"]', { timeout: 60_000 });
  const drawer = page.locator("#drawer");

  // search, the grid as a map, a cell and its drawer with the cards, a localized view
  await page.goto("/");
  await ready();
  const field = page.getByRole("searchbox", { name: "Go to a group" });
  await field.fill("pi_7(S^4)");
  await field.press("Enter");
  await expect(page).toHaveURL(/\/classical-unstable\/#cell=4_7$/);
  await page.goto("/motivic-unstable/?base=C&level=sections");
  await ready();
  await page.goto("/classical-unstable/?coef=loc#cell=2_3");
  await expect(drawer).toContainText("Computed by the atlas");
  await page.goto("/classical-unstable/#cell=2_3");
  await expect(drawer).toContainText("Hatcher 2002");
  await expect(drawer.locator(".drawer-title")).not.toBeEmpty();
  await expect(page.locator("#cards")).toBeAttached();
  await drawer.locator("[data-close]").click();
  await page.goto("/classical-unstable/?coef=Q");
  await ready();

  // the pictures under the pointer
  await page.goto("/progress/");
  const tip = page.locator("#pg-tip");
  await page.locator("#classical_stable .pg-bar").hover({ position: { x: 1, y: 10 } });
  await expect(tip).toBeVisible();
  await expect(tip.locator("br")).not.toHaveCount(0); // markup, not its text

  // a sphere, a chart, a table with its downloads, the form, the lists filled from the API
  for (const [path, there] of [
    ["/classical-unstable/s/4/", "main h1"],
    ["/ext/classical/", "svg.ext-chart"],
    ["/classical-stable/t/toda_stable_stems/", ".downloads button[data-print]"],
    ["/contribute/", "#f-reference"],
    ["/submissions/", "main h1"],
    ["/refs/", "main h1"],
  ]) {
    await page.goto(path);
    await expect(page.locator(there).first(), path).toBeVisible();
  }
  expect(seen).toEqual([]);
  expect(w.errors).toEqual([]);
});

test("a string that reaches innerHTML past the site's own policy is refused", async ({ page }) => {
  const answer = await page.goto("/about/");
  const enforced = (answer.headers()["content-security-policy"] ?? "").includes("require-trusted-types-for 'script'");
  test.skip(LIVE && !enforced, "the server does not enforce it yet");
  expect(enforced).toBe(true);
  test.skip(!(await page.evaluate(() => "trustedTypes" in window)), "this browser has no Trusted Types");
  const tries = await page.evaluate(() => {
    const thrown = (act) => {
      try {
        act();
        return null;
      } catch (e) {
        return e.name;
      }
    };
    return [
      thrown(() => (document.createElement("p").innerHTML = "<b>x</b>")),
      thrown(() => trustedTypes.createPolicy("another", { createHTML: (x) => x })),
      thrown(() => trustedTypes.createPolicy("default", { createHTML: (x) => x })),
    ];
  });
  expect(tries).toEqual(["TypeError", "TypeError", "TypeError"]);
});

test("/.well-known/security.txt says where to report", async ({ request }) => {
  const answer = await request.get("/.well-known/security.txt");
  expect(answer.status()).toBe(200);
  expect(answer.headers()["content-type"]).toMatch(/^text\/plain/);
  const text = await answer.text();
  expect(text).toMatch(/^Contact: https:\/\//m);
  expect(text).toMatch(/^Expires: \d{4}-\d\d-\d\dT/m);
  expect(text).toMatch(/^Canonical: https:\/\/\S+\/\.well-known\/security\.txt$/m);
  // the contact on the site itself is there
  expect((await request.get("/impressum/")).ok()).toBe(true);
});
