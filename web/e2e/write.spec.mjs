// The write path (SPEC §11) and the pull-request path. The tests that submit skip themselves against a live site.
import { test, expect } from "@playwright/test";
import { execFileSync } from "node:child_process";
import { readdirSync, readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { LIVE, REPO_URL, watch } from "./common.mjs";

test("corrections: an open entry has a button to the form, prefilled with the entry and its cell; a settled one a link to object", async ({
  page,
  request,
  baseURL,
}) => {
  const w = watch(page, baseURL);
  await page.goto("/corrections/");
  // the table by paper: four cells a line, who says so, and a link to the argument
  const lines = page.locator(".corr-papers tbody tr");
  expect(await lines.count()).toBeGreaterThan(50);
  await expect(lines.locator("> td")).toHaveCount(4 * (await lines.count()));
  await expect(lines.locator(".badge")).toHaveCount(await lines.count());
  // the atlas's own corrections come first
  await expect(page.locator("main h2").first()).toHaveText("Corrections to the atlas");
  // no TeX left raw, in the locators of the sources either
  expect(await page.locator("main").evaluate((m) => m.innerText.includes("$"))).toBe(false);
  // every entry's page: an open one has the button (none is open since 2026-12-22, and the page says so), a settled one the link
  const { errata } = await (await request.get("/data/atlas.json")).json();
  const open = errata.filter((e) => e.resolution.state === "open").length;
  if (!open) await expect(page.locator("main")).toContainText("No entry is open at the moment.");
  for (const e of errata) {
    const html = await (await request.get(`/corrections/${e.id}/`)).text();
    expect(html, e.id).toContain(e.resolution.state === "open" ? "Resolve this" : "Is this wrong? Tell us");
  }
  // the address such a button has, for one entry
  await page.goto(
    "/contribute/?atlas=motivic_unstable&target=p%3D3%2Cq%3D2&source=a%3D6%2Cb%3D3&item=abh_survey_bijectivity_claim",
  );
  await expect(page).toHaveURL(/\/contribute\/\?/);
  await expect(page.locator("#f-atlas")).toHaveValue("motivic_unstable");
  await expect(page.locator("#f-target")).toHaveValue("p=3,q=2");
  await expect(page.locator("#f-source")).toHaveValue("a=6,b=3");
  await expect(page.locator("#f-item")).toHaveValue("abh_survey_bijectivity_claim");
  await expect(page.locator("#started-from")).toContainText("correction");
  await expect(page.locator("#started-from")).toContainText("Say what settles it");
  await expect(page.locator("#f-description")).toHaveValue(/^About the correction “/);
  expect(w.errors).toEqual([]);
});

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
  await page.selectOption("#f-atlas", "classical_unstable"); // the reader may switch atlas
  await expect(page.locator("#keys-hint")).toContainText("indices n");
  await page.fill("#f-reference", "Toda, Composition methods, 1962");
  await page.fill("#f-description", "e2e: the classical group, for comparison");
  await page.check('input[name="consent"]');
  await page.click('button[type="submit"]');
  await expect(page.locator("h1")).toHaveText("Thank you");
  await page.goto("/submissions/");
  // by its text: another test may submit at the same moment, and the newest stands first
  const sub = page.locator("ol.submissions > li", { hasText: "Toda, Composition methods" }).first();
  await expect(sub).toContainText("Toda, Composition methods");
  await expect(sub).toContainText("pending");
  await expect(sub).not.toContainText("e2e: the classical group");
  expect(w.foreign).toEqual([]);
  expect(w.errors).toEqual([]);
});

test("report a mistake: from a result's page and from a cell, without a reference, listed; the votes are gone", async ({
  page,
  baseURL,
}) => {
  test.skip(LIVE, "never submit to a live site");
  const w = watch(page, baseURL);
  await page.goto("/motivic-unstable/?base=C&level=sections");
  await page.locator('#grid button.cell[aria-label*="a = 6, b = 4"]').click();
  await expect(page.locator("#drawer .actions a")).toHaveText(["Add information", "Report a mistake"]);
  await page.locator("#drawer a", { hasText: "Report a mistake" }).click();
  await expect(page.locator("h1")).toHaveText("Report a mistake");
  await expect(page.locator("#f-source")).toHaveValue("a=6,b=4");
  // what the votes had stored goes on the next visit; nothing else is kept in the browser (privacy page)
  await page.evaluate(() => localStorage.setItem("spheres-votes", "{}"));
  await page.goto("/motivic-unstable/e/pi_1_0_of_s_2_1/");
  expect(await page.evaluate(() => [localStorage.length, sessionStorage.length, document.cookie])).toEqual([0, 0, ""]);
  await expect(page.locator("main button", { hasText: /confirm|doubt/ })).toHaveCount(0);
  await page.locator(".actions a", { hasText: "Report a mistake" }).click();
  await expect(page.locator("h1")).toHaveText("Report a mistake");
  await expect(page).toHaveTitle(/^Report a mistake/);
  await expect(page.locator("#f-item")).toHaveValue("pi_1_0_of_s_2_1");
  await page.fill("#f-description", "e2e: the base is wrong");
  await page.check('input[name="consent"]');
  await page.click('button[type="submit"]'); // no reference
  await expect(page.locator("h1")).toHaveText("Thank you");
  await page.goto("/submissions/");
  const sub = page.locator("ol.submissions > li", { hasText: "a mistake in the atlas" }).first();
  await expect(sub).toContainText("a mistake in the atlas");
  await expect(sub).not.toContainText("e2e: the base is wrong");
  await page.goto("/mod/");
  await expect(page.locator("table.modlist").first()).toContainText("Mistake");
  // the form itself still asks for a reference, and offers the other way
  await page.goto("/contribute/");
  await expect(page.locator("#f-reference")).toHaveJSProperty("required", true);
  await page.goto("/votes/doubts/"); // the old address
  await expect(page).toHaveURL(/\/contribute\/\?about=mistake$/);
  await expect(page.locator("#f-reference")).toHaveJSProperty("required", false);
  expect(w.foreign).toEqual([]);
  expect(w.errors).toEqual([]);
});

test("pull requests: /contribute/ and About offer them beside the form, with the rules and CONTRIBUTING.md", async ({
  page,
  baseURL,
}) => {
  const w = watch(page, baseURL);
  await page.goto("/contribute/");
  await expect(page.locator('nav[aria-label="Main"] a[href="/contribute/"]')).toHaveText("Contribute");
  const pr = page.locator("#pull-request");
  await expect(pr.locator("h2")).toHaveText("As a pull request");
  await expect(pr.locator(`a[href="${REPO_URL}"]`)).toHaveText("github.com/konradvoelkel/spheres");
  await expect(pr.locator(`a[href="${REPO_URL}/blob/main/CONTRIBUTING.md"]`)).toHaveText("CONTRIBUTING.md");
  await expect(pr).toContainText("a source with its locator");
  await expect(pr).toContainText("unverified until the cited statement has been read at its locator");
  await expect(pr).toContainText("CC0 1.0");
  await expect(page.locator("#pull-request ~ #find-source h2")).toHaveText("Find a source we have not seen");
  await page.goto("/about/");
  await expect(page.locator(`#contributing ~ p a[href="${REPO_URL}/blob/main/CONTRIBUTING.md"]`)).toBeVisible();
  await expect(page.locator("main")).toContainText("pull request");
  expect(w.errors).toEqual([]);
});

test.describe("with PUBLIC_REPO empty", () => {
  // A second tree from the same bundle with PUBLIC_REPO empty; its pages are served in place of dist/'s. check.sh and CI build
  // it beside dist/ (site/build.sh, E2E_NO_REPO=1) and say so with the same variable here; without it the test builds it.
  const OUT = "build/e2e-no-repo";
  test.describe.configure({ mode: "serial" });
  test.skip(LIVE, "builds a tree locally");
  test.beforeAll(async ({}, testInfo) => {
    if (process.env.E2E_NO_REPO === "1") return;
    testInfo.setTimeout(180_000);
    const envFile = "build/e2e-no-repo.env";
    writeFileSync(envFile, readFileSync("site/site.env", "utf8").replace(/^PUBLIC_REPO=.*$/m, "PUBLIC_REPO="));
    execFileSync("node", ["web/build.mjs", "--env", envFile, "--out", OUT], {
      env: { ...process.env, SPHERES_WRITE: "0" },
      stdio: "ignore",
    });
  });
  const serve = (page, path) =>
    page.route(
      (u) => u.pathname === path,
      (route) =>
        route.fulfill({
          contentType: "text/html; charset=utf-8",
          body: readFileSync(join(OUT, path, "index.html"), "utf8"),
        }),
    );

  test("no page links the repository, /contribute/ offers no pull request, no Lean source link", async ({
    page,
    baseURL,
  }) => {
    const w = watch(page, baseURL);
    await serve(page, "/contribute/");
    await serve(page, "/about/");
    await page.goto("/contribute/");
    await expect(page.locator("#pull-request")).toHaveCount(0);
    await expect(page.locator('a[href*="github.com/konradvoelkel"]')).toHaveCount(0);
    // finding a source not yet seen is a way to contribute, with or without the form and the repository
    await expect(page.locator('#find-source a[href="/refs/#not-seen"]')).toBeVisible();
    await page.goto("/about/");
    await expect(page.locator("main")).not.toContainText("pull request");
    await expect(page.locator('a[href*="github.com/konradvoelkel"]')).toHaveCount(0);
    const linking = readdirSync(OUT, { recursive: true })
      .filter((f) => f.endsWith(".html"))
      .filter((f) => readFileSync(join(OUT, f), "utf8").includes("github.com/konradvoelkel/spheres"));
    expect(linking).toEqual([]);
    expect(w.foreign).toEqual([]);
    expect(w.errors).toEqual([]);
  });
});

test("a submission that names no item, but a word JavaScript knows, hides no other", async ({ page }) => {
  const words = ["constructor", "__proto__", "toString"];
  const row = { status: "pending", created: "2026-12-16T12:00:00Z", description: "x" };
  const rows = words.map((word, i) => ({ ...row, id: i + 1, item: word, atlas: word, base: word }));
  await page.route("**/api/submissions", (route) => route.fulfill({ json: rows }));
  await page.goto("/submissions/");
  const listed = page.locator("ol.submissions > li");
  await expect(listed).toHaveCount(words.length);
  for (const [i, word] of words.entries())
    await expect(listed.nth(i).locator("dt:text-is('Starting from') + dd")).toHaveText(word);
  await page.goto("/contribute/?atlas=classical_unstable&item=constructor");
  await expect(page.locator("#keys-hint")).not.toBeEmpty();
  await expect(page.locator("#started-from")).toBeHidden();
});

test("the form accepts the stable column it was opened from (n=inf), and still refuses what is no index", async ({
  page,
}) => {
  await page.goto("/classical-su/#cell=inf_3");
  await page.locator("#drawer a", { hasText: "Add information" }).click();
  await expect(page).toHaveURL(/\/contribute\/\?/);
  const target = page.locator("#f-target");
  await expect(target).toHaveValue("n=inf");
  const valid = () => target.evaluate((field) => field.checkValidity());
  expect(await valid()).toBe(true);
  for (const [value, ok] of [
    ["n = inf", true],
    ["p=3,q=2", true],
    ["n=-1", true],
    ["k=inf", false],
    ["n=infinite", false],
  ]) {
    await target.fill(value);
    expect([value, await valid()]).toEqual([value, ok]);
  }
});

test("an accepted submission links what it became: an effort, a tool, a problem, a reference", async ({
  page,
  request,
}) => {
  const atlas = await (await request.get("/data/atlas.json")).json();
  const effort = atlas.efforts.find((ef) => ef.kind !== "tool");
  const tool = atlas.efforts.find((ef) => ef.kind === "tool");
  const settled = (p) => ["proved", "refuted"].includes(p.status);
  const openProblem = atlas.problems.find((p) => !settled(p));
  const solved = atlas.problems.find(settled);
  const became = [
    ["efforts", effort.id, `/lean/elsewhere/#effort-${effort.id}`],
    ["efforts", tool.id, `/tools/others/#effort-${tool.id}`],
    ["problems", openProblem.id, `/open/#problem-${openProblem.id}`],
    ["problems", solved.id, `/open/solved/#problem-${solved.id}`],
    ["references", atlas.references[0].id, `/refs/#ref-${atlas.references[0].id}`],
  ];
  const row = { id: 1, status: "published", created: "2026-12-16T12:00:00Z", description: "x" };
  const applied = became.map(([collection, id]) => ["add", collection, id]);
  await page.route("**/api/submissions", (route) => route.fulfill({ json: [{ ...row, applied }] }));
  await page.goto("/submissions/");
  const links = page.locator("ol.submissions dt:text-is('Became') + dd a");
  await expect(links).toHaveCount(became.length);
  for (const [i, [, id, url]] of became.entries()) {
    await expect(links.nth(i)).toHaveAttribute("href", url);
    await expect(links.nth(i)).not.toHaveText(id);
    const [path, anchor] = url.split("#");
    expect(await (await request.get(path)).text()).toContain(`id="${anchor}"`);
  }
});
