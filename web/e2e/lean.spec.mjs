// The Lean pages, and what other pages say about Lean.
import { test, expect } from "@playwright/test";
import { readFileSync } from "node:fs";
import { LIVE, NO_AUDIT, NO_AUDIT_WHY, REPO_URL, extractedWords, watch } from "./common.mjs";

test("Lean roadmap: the summary, what it counts, item pages have a Lean section", async ({ page, baseURL }) => {
  test.skip(NO_AUDIT, NO_AUDIT_WHY);
  const w = watch(page, baseURL);
  await page.goto("/lean/");
  await expect(page.locator("h1")).toHaveText("Lean 4 formalization of homotopy groups of spheres: roadmap");
  await expect(page.locator("main")).toContainText("Nothing here is “proved in Lean” while its proof has a sorry");
  // every notion is a definition, so the page does not speak of placeholders (Konrad, 2026-12-16); other projects' rules may
  const noPlaceholder = async (selectors) => {
    for (const s of selectors) await expect(page.locator(s).first()).not.toContainText(/placeholder/i);
  };
  await noPlaceholder([".lede", "nav.subnav", ".lean-summary"]);
  const cards = page.locator(".cards.lean-summary .card");
  await expect(cards).toHaveCount(3);
  // proved first, then what is stated but not proved, and the counts add up to every statement
  await expect(cards.nth(0).locator("h2")).toHaveText(/^\d+ formally proved with Lean$/);
  await expect(cards.nth(1).locator("h2")).toHaveText(/^\d+ formalized with Lean, not proved yet$/);
  await expect(cards.nth(2).locator("h2")).toHaveText(/^\d+ statement not formalized here$/);
  // every card is a link to where its statements are listed (Konrad, 2026-12-07)
  const hrefs = await cards.locator("h2 > a").evaluateAll((as) => as.map((a) => a.getAttribute("href")));
  expect(hrefs).toEqual(["#proved", "/lean/statements/", "/lean/statements/#skipped"]);
  await cards.nth(0).locator("h2 > a").click();
  await expect(page).toHaveURL(/#proved$/);
  await expect(page.locator("#proved")).toHaveText("Proved in Lean");
  // the catalogue on pages of its own (SPEC §9.15); an old address of each kind still arrives
  for (const [anchor, path] of [
    ["effort-arend_lib_homotopy", "/lean/elsewhere/"],
    ["glossary", "/lean/definitions/"],
    ["lean-def-StableStem", "/lean/definitions/"],
    ["atlas-classical_su", "/lean/statements/classical-su/"],
    ["atlas-etale", "/lean/statements/"], // one item with a statement: a line, no page (2026-12-28)
    ["skipped", "/lean/statements/"],
  ]) {
    await page.goto(`/lean/#${anchor}`);
    await expect(page).toHaveURL(new RegExp(`${path}#${anchor}$`));
    await expect(page.locator(`#${anchor}`)).toBeInViewport();
    await page.goto("about:blank");
  }
  // an atlas with hardly any statement has a line among the atlases; its old address leads there
  await page.goto("/lean/statements/etale/");
  await expect(page).toHaveURL(/\/lean\/statements\/#atlas-etale$/);
  await expect(page.locator("#atlas-etale")).toBeInViewport();
  await expect(page.locator("#atlas-etale")).toContainText("a statement for");
  // the two motivic spectra have statements, so a page of their own
  await page.goto("/lean/statements/motivic-spectra/");
  await expect(page).toHaveURL(/\/lean\/statements\/motivic-spectra\/$/);
  await expect(page.locator("main table").first()).toContainText("MotivicSpectra/Families.lean");
  await page.goto("/lean/statements/");
  // an open value without a bound has nothing to state: listed apart, not among the missing statements (Konrad, 2026-12-18)
  await expect(page.locator("#open-values")).toHaveText("Open values");
  await expect(page.locator("#open-values + p")).toContainText(/^\d+ values? of the atlas (is|are) open/);
  await expect(page.locator("#open-values ~ ul").first().locator("li a").first()).toBeVisible();
  await expect(page.locator("#skipped ~ .tablewrap").first()).not.toContainText("The value is open");
  await page.goto("/lean/definitions/");
  await noPlaceholder(["#glossary + p", "#toolchain + dl"]);
  await expect(page.locator("#toolchain + dl")).toContainText("mathlib");
  await expect(page.locator("#toolchain + dl")).toContainText(/TauCeti\s*main-\d{4}-\d{2}-\d{2}/);
  await expect(page.locator("#glossary + p")).toContainText("this project defines it");
  await page.goto("/lean/elsewhere/");
  // the other proof systems come in three groups, homotopy type theory first (Konrad, 2026-12-16)
  await expect(page.locator("#other-systems ~ h3")).toHaveText([
    "HoTT",
    "Lean (also older Lean/mathlib versions)",
    "Other",
  ]);
  await expect(
    page
      .locator("#other-hott ~ .tablewrap")
      .first()
      .locator("#effort-arend_lib_homotopy, #effort-rzk_shott, #effort-unimath_circle_ktheory"),
  ).toHaveCount(3);
  await page.goto("/motivic-stable/f/rso_first_stem/");
  await expect(page.locator("h2#lean + dl.facts")).toContainText("lean/AtlasOfSpheres/");
  // the C₂ stable stems are a real definition (EquivariantStable.lean)
  await page.goto("/c2-stable/t/araki_iriye_low_stems/");
  await expect(page.locator("h2#lean + dl.facts")).toContainText("lean/AtlasOfSpheres/");
  // every value of a table links to its own statement, on the table's Lean page (SEO audit 2026-12-07)
  const cell = page.locator('td a[href*="/lean/#lean-"]').first();
  const href = await cell.getAttribute("href");
  await page.goto(href);
  await expect(page.locator(`#${href.split("#")[1]} pre`)).toContainText("C2StablePi");
  // a family on mathlib's homotopy groups only, proved with TauCeti, and an entry without a statement, with the reason
  await page.goto("/classical-unstable/f/pi_i_s1_vanishing/");
  await expect(page.locator("h2#lean + dl.facts")).toContainText("lean/AtlasOfSpheres/");
  await expect(page.locator("#lean-pi_i_s1_vanishing")).toContainText("theorem pi_i_s1_vanishing");
  // the top of the trust ladder (Konrad, 2026-12-07: no expert review): every Lean statement proved, so the badge, a link
  // to the Lean section
  await expect(page.locator(".badge.lean_proved")).toHaveText("proved in Lean");
  await expect(page.locator(".badge.lean_proved")).toHaveAttribute(
    "href",
    "/classical-unstable/f/pi_i_s1_vanishing/#lean",
  );
  await expect(page.locator("main")).not.toContainText("expert reviewed");
  // a table cell's statement shows its proof and says whether it is proved (Konrad, 2026-12-07: "by …" read as nothing);
  // the statements are on the table's Lean page, the lemma the proof names in the glossary on /lean/
  await page.goto("/classical-unstable/t/toda_unstable_table/");
  const lp = "/classical-unstable/t/toda_unstable_table/lean/";
  await expect(page.locator(`td a[href="${lp}#lean-toda_unstable_table-n1_i1"]`)).toHaveText("✓ proved in Lean");
  await expect(page.locator(`td a[href="${lp}#lean-toda_unstable_table-n2_i6"]`)).toHaveText(
    "proof not yet formalized",
  );
  await expect(page.locator('h2#lean ~ p a[href="/classical-unstable/t/toda_unstable_table/lean/"]')).toHaveCount(1);
  await page.locator(`td a[href="${lp}#lean-toda_unstable_table-n1_i1"]`).click();
  await expect(page).toHaveURL(new RegExp(`${lp}#lean-toda_unstable_table-n1_i1$`));
  const n1i1 = page.locator("#lean-toda_unstable_table-n1_i1");
  await expect(n1i1).toBeVisible();
  await expect(n1i1.locator(".lean-proof")).toContainText("✓ proved");
  await expect(n1i1.locator("pre")).toContainText("exact spherePi_one_one");
  await expect(n1i1.locator("pre")).not.toContainText("…");
  await expect(page.locator("#lean-toda_unstable_table-n2_i6 .lean-proof")).toContainText("proof not yet formalized");
  await expect(page.locator("#lean-toda_unstable_table-n2_i6 pre")).toContainText("sorry");
  await n1i1.locator('pre a[href="/lean/definitions/#lean-def-spherePi_one_one"]').click();
  await expect(page).toHaveURL(/\/lean\/definitions\/#lean-def-spherePi_one_one$/);
  await expect(page.locator("#lean-def-spherePi_one_one")).toBeVisible();
  await expect(page.locator("#lean-def-spherePi_one_one")).toContainText("Circle.fundamentalGroupMulEquiv");
  // an item whose value is open has no statement (pi_1_0_of_s_2_1 stood here until it got one, 2026-12-18)
  await page.goto("/motivic-unstable/e/spec_z_pi_3_2_of_s_3_2/");
  await expect(page.locator("h2#lean + p")).toContainText("No Lean statement");
  await expect(page.locator(".badge.lean_proved")).toHaveCount(0);
  expect(w.foreign).toEqual([]);
  expect(w.errors).toEqual([]);
});

test("proved in Lean per cell, an honest Completeness line, targets that are still open (UX review 2026-12-07)", async ({
  page,
  request,
  baseURL,
}) => {
  test.skip(NO_AUDIT, NO_AUDIT_WHY);
  const { errors } = watch(page, baseURL);
  const drawer = page.locator("#drawer");
  const dd = (k) => drawer.locator("dt", { hasText: new RegExp(`^${k}$`) }).locator("xpath=following-sibling::dd[1]");
  // π₃(S²) = ℤ: its cell of the Toda table is proved in Lean, though the table as a whole is not
  await page.goto("/classical-unstable/#cell=2_3");
  const c = page.locator('#grid button.cell[aria-label^="i = 3, n = 2:"]');
  await expect(c.locator(".lean-mark")).toHaveText("Lean");
  await expect(c).toHaveAttribute("aria-label", /; proved in Lean/);
  await expect(dd("Verification")).toContainText("proved in Lean");
  await expect(dd("Lean").locator("a")).toHaveAttribute("href", /#lean-toda_unstable_table-n2_i3$/);
  // π₆(S³) = ℤ/12: not proved in Lean, no mark (π₄(S³) since 2026-12-17, π₅(S³) since 2026-12-20)
  await page.goto("/classical-unstable/#cell=3_6");
  await expect(page.locator('#grid button.cell[aria-label^="i = 6, n = 3:"] .lean-mark')).toHaveCount(0);
  await expect(dd("Verification")).not.toContainText("proved in Lean");
  // both kinds of proof can be filtered (Konrad, 2026-12-16)
  const inLean = page.locator("#grid .cell.lean");
  const litOnly = page.locator('#grid .cell[data-status="proved"]:not(.lean)');
  const box = (v) => page.locator(`#controls input[name="status"][value="${v}"]`);
  await page.goto("/classical-unstable/?verif=checked&status=proved");
  await expect(box("lean")).toBeChecked();
  await expect(box("literature")).toBeChecked();
  await expect(box("own")).toBeChecked();
  expect(await inLean.count()).toBeGreaterThan(0);
  await expect(page.locator("#grid .cell.lean.filtered")).toHaveCount(0);
  await page.locator("details#filters > summary").click();
  await box("literature").uncheck();
  await box("own").uncheck();
  await expect(page).toHaveURL(/status=lean(&|$)/);
  await expect(page.locator('#grid .cell[data-status="proved"]:not(.lean):not(.filtered)')).toHaveCount(0);
  await expect(page.locator("#grid .cell.lean.filtered")).toHaveCount(0);
  await box("lean").uncheck();
  await box("literature").check();
  await expect(page.locator("#grid .cell.lean:not(.filtered)")).toHaveCount(0);
  expect(await litOnly.count()).toBeGreaterThan(0);
  await page.goto("/classical-unstable/#cell=3_4");
  // Completeness: a cell with only a p-primary or a rationalized value is not one "with a value"; the parts add up
  await page.locator(".databox summary").click();
  const line = await page.locator(".databox [data-complete] [data-view]:visible").textContent();
  expect(line).not.toContain("cells with a value");
  const total = Number(/of the (\d+) cells/.exec(line)[1]);
  const parts = [...line.slice(line.indexOf("):")).matchAll(/(\d+) (?:cells? )?(?:with|open)/g)].map((m) =>
    Number(m[1]),
  );
  expect(parts.reduce((a, b) => a + b, 0)).toBe(total);
  // /lean/: a proved target is not in the targets table; the JSON marks it
  const tj = await (await request.get("/data/lean-targets.json")).json();
  for (const t of tj.targets) expect(t.lean_proved).toBe(t.lean.length > 0 && t.lean.every((s) => s.lean_proved));
  const proved = tj.targets.filter((t) => t.lean_proved);
  expect(proved.length).toBeGreaterThan(0);
  expect(new Set(tj.targets.filter((t) => t.cell).map((t) => t.lean[0]?.decl)).size).toBe(
    tj.targets.filter((t) => t.cell).length,
  );
  await page.goto("/lean/#targets");
  const table = page.locator("#targets ~ .tablewrap").first();
  for (const t of proved) for (const s of t.lean) await expect(table).not.toContainText(s.decl);
  await expect(page.locator("#targets-proved")).toContainText("toda_unstable_table.n1_i1");
  // every target of the first table is one statement that is still open; the second table has none here
  for (const t of tj.targets.filter((x) => !x.lean_proved)) expect(t.lean.length).toBeLessThanOrEqual(1);
  // the proved list shows results, and a cell that a general theorem covers is in the fold
  await expect(page.locator("#proved-general")).toBeVisible();
  const pi3s2 = page.locator('a[href$="#lean-toda_unstable_table-n2_i3"]').first();
  await expect(page.locator("#proved-instances").locator(pi3s2)).toHaveCount(1);
  await expect(page.locator("#covers + ul > li")).toHaveCount(5);
  expect(errors).toEqual([]);
});

test("Lean sources: a statement links its file at the built commit and its line; the item's facts link the file", async ({
  page,
  request,
  baseURL,
}) => {
  const w = watch(page, baseURL);
  await page.goto("/classical-unstable/f/classical_degree/");
  const src = page.locator(".lean-stmt a.lean-src").first();
  const href = await src.getAttribute("href");
  expect(href).toMatch(new RegExp(`^${REPO_URL}/blob/[0-9a-f]{7,40}/lean/AtlasOfSpheres/.+\\.lean#L\\d+$`));
  // the commit in the link is the one the footer names, and the footer's commit links to the files at that commit
  // (to the repository for a build with local changes); "Source code" links to the repository
  const built = (await (await request.get("/data/atlas.json")).json()).commit;
  const commit = built.replace("+dirty", "");
  expect(href).toContain(`/blob/${commit}/`);
  const footerCommit = page.locator("footer a.commit");
  await expect(footerCommit).toHaveText(built);
  await expect(footerCommit).toHaveAttribute(
    "href",
    built.endsWith("+dirty") ? REPO_URL : `${REPO_URL}/tree/${commit}`,
  );
  await expect(page.locator("footer a.source")).toHaveAttribute("href", REPO_URL);
  if (!LIVE) {
    // the line holds the declaration
    const [, file, line] = href.match(/\/blob\/[0-9a-f]+\/(.+)#L(\d+)$/);
    const decl = (await page.locator(".lean-stmt pre").first().textContent()).match(
      /(?:theorem|lemma|def) ([\w.']+)/,
    )[1];
    expect(readFileSync(file, "utf8").split("\n")[Number(line) - 1]).toContain(decl.replace(/^.*\./, ""));
  }
  await expect(page.locator(`dl.facts a[href^="${REPO_URL}/blob/"] code`).first()).toHaveText(/^lean\//);
  expect(w.errors).toEqual([]);
});

// SEO audit 2026-12-07, second round: the Lean boilerplate once. TauCeti.lean's definitions are a glossary on /lean/,
// which item pages link; /lean/ says "proof not yet formalized" for sorry; the "proved in Lean" badge is a link.
test("Lean boilerplate: the names once on /lean/definitions/, item pages link there, the badge links the statement", async ({
  page,
  request,
}) => {
  test.skip(NO_AUDIT, NO_AUDIT_WHY);
  const lean = await (await request.get("/lean/definitions/")).text();
  expect(lean).toContain('<h2 id="glossary">What the names mean</h2>');
  for (const n of ["Sphere", "SpherePi", "StableStem", "spherePi_one_one"])
    expect(lean).toContain(`<pre id="lean-def-${n}">`);
  expect(lean).not.toContain("not proved yet (sorry)");
  expect(await (await request.get("/lean/statements/maps/")).text()).toContain("proof not yet formalized");
  const url = "/classical-stable/e/classical_stable_pi_61/";
  const html = await (await request.get(url)).text();
  expect(html).not.toContain("What the names mean:");
  expect(html).not.toContain('<pre id="lean-def-');
  expect(html).toContain('href="/lean/definitions/#glossary"');
  expect(html).toContain('<a href="/lean/definitions/#lean-def-StableStem">StableStem</a>');
  // a name defined in a second file: linked from its statement, with its file named
  const theta = await (await request.get("/classical-stable/e/classical_stable_pi_126_theta6/")).text();
  const def = "lean-def-StableStem-AdamsFiltrationAtLeast";
  expect(theta).toContain(`<a href="/lean/definitions/#${def}">StableStem.AdamsFiltrationAtLeast</a>`);
  expect(theta).toContain("AdamsFiltration.lean</code>: <a");
  expect(lean).toContain(`<pre id="${def}">`);
  // in file order: the notions of TauCeti.lean first
  const at = (n) => lean.indexOf(`<pre id="lean-def-${n}">`);
  expect(at("Sphere")).toBeLessThan(at("StableStem"));
  expect(at("StableStem")).toBeLessThan(at("IsZeroOnHomology"));
  const leanText = html.slice(html.indexOf('<h2 id="lean">'), html.indexOf("<h2>How to cite</h2>"));
  expect(extractedWords(leanText) / extractedWords(html.slice(html.indexOf("<body")))).toBeLessThan(0.15);
  // π₃(S²) = ℤ on the page of S²: proved in Lean, the badge a link to the statement on the Toda table's Lean page
  await page.goto("/classical-unstable/s/2/");
  const badge = page.locator("tr#pi-3 a.badge.lean_proved");
  await expect(badge).toHaveText("proved in Lean");
  await expect(badge).toHaveAttribute(
    "href",
    "/classical-unstable/t/toda_unstable_table/lean/#lean-toda_unstable_table-n2_i3",
  );
  await badge.click();
  await expect(page.locator("#lean-toda_unstable_table-n2_i3 .lean-proof")).toContainText("✓ proved in Lean");
});

test("a stem's page says which Ext classes Lean has checked, and that this proves no group (SPEC §5.6)", async ({
  page,
}) => {
  const line = page.locator("#adams ~ p", { hasText: "Lean has checked" });
  await page.goto("/classical-stable/stem/3/");
  await expect(line).toContainText("exactly 3 classes with stem + filtration ≤ 30");
  await expect(line).toContainText("does not prove the group");
  await expect(line).not.toContainText("another way");
  await page.goto("/classical-stable/stem/2/"); // the group itself is proved, without Ext
  await expect(line).toContainText("another way");
  await page.goto("/classical-stable/stem/30/"); // every class lies beyond the range
  await expect(page.locator("#adams")).toBeVisible();
  await expect(line).toHaveCount(0);
});
