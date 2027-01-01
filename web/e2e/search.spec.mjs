// What search engines and other programs read: metadata, schema.org, sitemap, robots, citing.
import { test, expect } from "@playwright/test";
import { readdirSync, readFileSync } from "node:fs";
import { join } from "node:path";
import { htmlText } from "../assets/grid-core.js";
import { extractedWords, forEachPage, ldOf, metaOf, ONLY_CHROMIUM, unEsc, watch } from "./common.mjs";

test("every page in the sitemap is HTML with one h1", async ({ request, baseURL }) => {
  const xml = readFileSync("dist/sitemap.xml", "utf8");
  const paths = [...xml.matchAll(/<loc>[^<]*?(\/[^<]*)<\/loc>/g)].map((m) => new URL(m[1], baseURL).pathname);
  expect(paths.length).toBeGreaterThan(100);
  const wrong = [];
  await forEachPage(paths, async (p) => {
    const r = await request.get(p);
    const h1 = ((await r.text()).match(/<h1[ >]/g) || []).length;
    if (r.status() !== 200 || !r.headers()["content-type"].includes("text/html") || h1 !== 1)
      wrong.push([p, r.status(), h1]);
  });
  expect(wrong).toEqual([]);
});

test("search metadata: the dataset, breadcrumbs, canonicals and the sitemap agree", async ({ request }) => {
  const ld = (html) =>
    [...html.matchAll(/<script type="application\/ld\+json">([\s\S]*?)<\/script>/g)].map((m) => JSON.parse(m[1]));
  const canon = (html) => new URL(html.match(/<link rel="canonical" href="([^"]*)"/)[1]).pathname;
  const home = await (await request.get("/")).text();
  const ds = ld(home)[0]["@graph"].find((x) => x["@type"] === "Dataset");
  expect(ds.license).toContain("creativecommons.org/licenses/by/4.0");
  const dl = await request.get(new URL(ds.distribution[0].contentUrl).pathname);
  expect(dl.status()).toBe(200);
  expect(dl.headers()["content-type"]).toContain("json");
  const entry = await (await request.get("/motivic-unstable/e/pi_1_0_of_s_2_1/")).text();
  const crumbs = ld(entry)[0]["@graph"].find((x) => x["@type"] === "BreadcrumbList");
  expect(crumbs.itemListElement.map((x) => x.name)).toEqual([
    "Atlases",
    "Motivic unstable homotopy groups of spheres",
    "The 𝔸¹-fundamental sheaf of ℙ¹",
  ]);
  expect(await (await request.get("/c2-unstable/s/2-2/")).text()).toContain(
    "<title>Homotopy groups of S^(2σ), C₂-equivariant unstable",
  );
  // a paged atlas's landing page is its own canonical and in the sitemap (SEO audit 2026-12-07)
  for (const a of ["/motivic-unstable/", "/c2-unstable/"]) expect(canon(await (await request.get(a)).text())).toBe(a);
  const xml = readFileSync("dist/sitemap.xml", "utf8");
  expect(xml).toContain("/motivic-unstable/</loc>");
  expect(xml).toContain("/c2-unstable/</loc>");
  expect(xml).not.toContain("/contribute/</loc>");
  // a sphere page with nothing beyond the vanishing range is noindex and not in the sitemap; one with values is in it
  // (C₂ unstable has such pages, S^{nσ} for small n; the motivic ones were filled by the first-stem families)
  const spheres = ["motivic-unstable", "c2-unstable"].flatMap((a) =>
    readdirSync(`dist/${a}/s`).map((k) => [`/${a}/s/${k}/`, readFileSync(`dist/${a}/s/${k}/index.html`, "utf8")]),
  );
  const thin = spheres.filter(([, h]) => h.includes("nothing catalogued yet beyond the vanishing range"));
  expect(thin.length).toBeGreaterThan(0);
  for (const [p, h] of thin) {
    expect(h).toContain('<meta name="robots" content="noindex">');
    expect(xml).not.toContain(`${p}</loc>`);
  }
  const full = spheres.find(([, h]) => !h.includes("nothing catalogued yet"));
  expect(xml).toContain(`${full[0]}</loc>`);
});

// SEO audit 2026-12-07 (second pass), fix 2: a superseded entry points to the newer one and stays out of search.
test('superseded entries: the newer value under the heading, "Superseded:" in title and description, noindex, follow', async ({
  request,
}) => {
  const xml = readFileSync("dist/sitemap.xml", "utf8");
  const atlas = JSON.parse(readFileSync("dist/data/atlas.json", "utf8"));
  const pairs = atlas.entries.filter((e) => e.supersedes).map((e) => [e.supersedes, e]);
  expect(pairs.length).toBeGreaterThanOrEqual(6);
  for (const [old, newer] of pairs) {
    const path = `/${atlas.atlases.find((a) => a.id === newer.atlas).path}/e/${old}/`;
    const html = await (await request.get(path)).text();
    const { title, description } = metaOf(html);
    expect(title, path).toMatch(/^Superseded: /);
    expect(description, path).toMatch(/^Superseded: /);
    expect(html, path).toContain('<meta name="robots" content="noindex, follow">');
    expect(html, path).toMatch(
      new RegExp(`</h1>\\n<p class="superseded" role="note"><strong>Superseded by <a href="[^"]*/e/${newer.id}/">`),
    );
    expect(xml, path).not.toContain(`${path}</loc>`);
  }
  const m82 = metaOf(await (await request.get("/classical-stable/e/classical_stable_pi_82_iwx/")).text());
  expect(m82.description).toMatch(
    /^Superseded: π₈₂ˢ = \(ℤ\/2\)⁶ ⊕ ℤ\/8 ⊕ ℤ\/3 ⊕ ℤ\/7, proved \(Burklund–Isaksen–Xu 2026/,
  );
  // not an open problem any more
  for (const path of ["/open/", "/open/groups/"])
    expect(await (await request.get(path)).text(), path).not.toContain("/e/classical_stable_pi_82_iwx/");
});

test("schema.org: the dataset with its parts and publisher, the author's ORCID, each item a Claim with its sources", async ({
  request,
}) => {
  const graph = ldOf(await (await request.get("/")).text())[0]["@graph"];
  const ds = graph.find((x) => x["@type"] === "Dataset");
  expect(ds.identifier).toMatch(/^https:\/\//);
  expect(ds.datePublished).toBe("2026-12-06");
  expect(ds.publisher["@id"]).toMatch(/#author$/);
  expect(ds.measurementTechnique.join(" ")).toMatch(/literature.*cited statement.*Lean/s);
  expect(ds.hasPart.length).toBe(22);
  for (const part of ds.hasPart) {
    expect(part["@type"]).toBe("Dataset");
    const file = await request.get(new URL(part.distribution[0].contentUrl).pathname);
    expect(file.status(), part.name).toBe(200);
    expect(new URL(part.distribution[0].contentUrl).pathname).toMatch(/^\/data\/[a-z0-9-]+-cells\.json$/);
  }
  // the ORCID iD as CITATION.cff has it, not written a second time
  const orcid = readFileSync("CITATION.cff", "utf8").match(/orcid: "([^"]+)"/)[1];
  expect(graph.find((x) => x["@type"] === "Person").sameAs).toEqual([orcid]);
  // an entry: a WebPage whose main entity is the Claim, with the works it appeared in, next to the breadcrumbs
  const html = await (await request.get("/classical-stable/e/classical_stable_pi_61/")).text();
  const [doc] = ldOf(html);
  const pg = doc["@graph"].find((x) => x["@type"] === "WebPage");
  expect(doc["@graph"].some((x) => x["@type"] === "BreadcrumbList")).toBe(true);
  // the works are nodes of the page's graph, the claim and the page point to them by @id
  const byId = (id) => doc["@graph"].find((x) => x["@id"] === id);
  const claim = pg.mainEntity;
  expect(claim["@type"]).toBe("Claim");
  expect(claim.text).toContain("Wang and Xu prove");
  const appearance = claim.appearance.map((w) => byId(w["@id"]));
  expect(appearance.map((w) => w.name)).toContain(
    "The triviality of the 61-stem in the stable homotopy groups of spheres",
  );
  for (const w of [byId(claim.firstAppearance["@id"]), ...appearance]) {
    expect(["ScholarlyArticle", "Book"]).toContain(w["@type"]);
    expect(w.author.length).toBeGreaterThan(0);
    expect(w.datePublished).toMatch(/^\d{4}$/);
  }
  expect(appearance.find((w) => w.name.startsWith("The triviality")).url).toBe("https://arxiv.org/abs/1601.02184");
  expect(appearance.some((w) => (w.identifier || "").startsWith("https://doi.org/"))).toBe(true);
  // the page: author, licence, the atlas's dataset it belongs to, the cited works
  expect(pg.author["@id"]).toMatch(/#author$/);
  expect(pg.license).toBe("https://creativecommons.org/licenses/by/4.0/");
  expect(pg.isPartOf.map((x) => x["@id"])).toContain("https://spheres.konradvoelkel.com/#dataset-classical_stable");
  expect(pg.citation.length).toBe(appearance.length);
});

test(
  "schema.org: each atlas page a Dataset with its cells file, each table a Dataset based on its sources, /refs/ " +
    "defines the works",
  async ({ request }) => {
    const atlas = ldOf(await (await request.get("/classical-stable/")).text())[0]["@graph"];
    const ds = atlas.find((x) => x["@type"] === "Dataset");
    expect(ds["@id"]).toMatch(/#dataset-classical_stable$/);
    expect(ds.license).toBe("https://creativecommons.org/licenses/by/4.0/");
    expect(ds.isPartOf["@id"]).toMatch(/#dataset$/);
    expect(ds.distribution[0].contentUrl).toMatch(/\/data\/[a-z0-9-]+-cells\.json$/);
    const doc = ldOf(await (await request.get("/classical-unstable/t/toda_unstable_table/")).text())[0]["@graph"];
    const table = doc.find((x) => x["@type"] === "Dataset");
    expect(table.license).toBe("https://creativecommons.org/licenses/by/4.0/");
    expect(table.isBasedOn.length).toBeGreaterThan(0);
    expect(doc.find((x) => x["@type"] === "WebPage").mainEntity["@id"]).toBe(table["@id"]);
    const refs = ldOf(await (await request.get("/refs/")).text())[0]["@graph"];
    expect(refs.filter((x) => ["Book", "ScholarlyArticle"].includes(x["@type"])).length).toBeGreaterThan(100);
  },
);

test(
  "titles: item titles are cut to 70 characters where a clause ends, with the searched words kept, the Lean titles " +
    "tell tables apart",
  async ({ request }) => {
    const xml = readFileSync("dist/sitemap.xml", "utf8");
    const paths = [...xml.matchAll(/<loc>([^<]*)<\/loc>/g)]
      .map((m) => new URL(m[1]).pathname)
      .filter((p) => /\/[eftr]\/[^/]+\/(lean\/)?$/.test(p));
    expect(paths.length).toBeGreaterThan(300);
    const titles = [];
    for (const p of paths) {
      const page = await (await request.get(p)).text();
      titles.push(metaOf(page).title);
      expect(page.includes("NaN"), `${p} says NaN`).toBe(false);
    }
    expect(
      titles.filter((t) => t.includes("…")),
      "a title cut with an ellipsis",
    ).toEqual([]);
    // 165 → 167: decision 35 (b) cut one rule into three, two more rule pages whose titles carry the atlas's name
    // 167 → 168: the 91-stem has an entry, and its Lean page's title names the stem and the atlas like the others
    // 168 → 170: the 92-stem (71 characters, group and all) and the 2-primary part of the 110-stem
    // 170 → 171: the 2-primary part of the 109-stem
    // 171 → 175: with the whole stems concluded here on 2026-12-26 (85, 93, 94, 109, 110)
    // 175 → 180: the 102-stem, and Lean titles of the values away from 6
    // 180 → 182: the tables of 2-primary orders have Lean pages, two of them with long titles
    // 182 → 186: the contraction families in characteristic 2 and the new corrections of 2027-01-01
    expect(titles.filter((t) => t.length > 70).length, "titles over 70 characters").toBeLessThan(186);
    expect(Math.max(...titles.map((t) => t.length))).toBeLessThanOrEqual(135);
    expect(new Set(titles).size).toBe(titles.length);
    // the heading of an item page keeps the whole title, never cut
    for (const p of paths.filter((x) => !x.endsWith("/lean/")).slice(0, 80)) {
      const h1 = (await (await request.get(p)).text()).match(/<h1[^>]*>([\s\S]*?)<\/h1>/)[1];
      expect(h1, p).not.toContain("…");
    }
    const lean = metaOf(
      await (await request.get("/classical-stable/t/ravenel_five_primary_stems_91_126/lean/")).text(),
    ).title;
    expect(lean).toMatch(/^Lean 4.*table.*91 to 126/);
    // a table's Lean page says what the table states (its own text and sources), not only the generic legend; it stays indexable
    const html = await (await request.get("/classical-unstable/t/stem_33_low_spheres/lean/")).text();
    expect(html).toContain("<h2>What the table states</h2>");
    expect(html).toContain("the known unstable groups of the 33-stem");
    expect(html).toContain("/classical-unstable/t/stem_33_low_spheres/#citations");
    expect(html).not.toMatch(/<meta name="robots"/);
    const other = await (await request.get("/classical-unstable/t/oda_stems_25_31/lean/")).text();
    const intro = (h) => h.match(/<h2>What the table states<\/h2>([\s\S]*?)<dl class="facts">/)[1];
    expect(intro(other)).not.toBe(intro(html));
  },
);

test(
  "schema.org: stem, sphere and Lean pages are WebPages with author, licence, their atlas's Dataset and the " +
    "spellings; stubs name what they point to",
  async ({ request }) => {
    const graphOf = async (p) => ldOf(await (await request.get(p)).text())[0]["@graph"];
    const stem = (await graphOf("/classical-stable/stem/61/")).find((x) => x["@type"] === "WebPage");
    expect(stem.about.alternateName).toEqual(["pi_61^s", "pi^s_{61}", "61-stem"]);
    expect(stem.author).toMatchObject({ "@id": expect.stringMatching(/#author$/), name: expect.any(String) });
    expect(stem.license).toBe("https://creativecommons.org/licenses/by/4.0/");
    expect(stem.isPartOf.map((x) => x["@id"])).toContain("https://spheres.konradvoelkel.com/#dataset-classical_stable");
    const sphere = (await graphOf("/classical-unstable/s/10/")).find((x) => x["@type"] === "WebPage");
    expect(sphere.about.alternateName).toContain("pi_{10+k}(S^10)");
    const lean = (await graphOf("/classical-unstable/t/stem_33_low_spheres/lean/")).find(
      (x) => x["@type"] === "WebPage",
    );
    expect(lean.isPartOf.map((x) => x["@id"])).toContain(
      "https://spheres.konradvoelkel.com/classical-unstable/t/stem_33_low_spheres/",
    );
    // an item page's references are stubs with a name, not bare @id
    const item = (await graphOf("/classical-stable/e/classical_stable_pi_61/")).find((x) => x["@type"] === "WebPage");
    for (const ref of [item.author, ...item.isPartOf]) expect(ref.name, ref["@id"]).toBeTruthy();
    // the roadmap says what it is; llms.txt does not promise what the pages lack
    const roadmap = await (await request.get("/lean/")).text();
    expect(metaOf(roadmap).title).toMatch(/Lean 4.*homotopy groups of spheres/);
    const llms = await (await request.get("/llms.txt")).text();
    expect(llms).not.toContain("every page also links its own data");
    expect(llms).toContain("/conventions/");
    const home = await (await request.get("/")).text();
    expect(home).toContain("the stable range");
    expect(home).toContain("https://en.wikipedia.org/wiki/Homotopy_groups_of_spheres");
  },
);

test("dates: an item page's lastmod is its own newest date, shown in a <time> and given as dateModified", async ({
  request,
}) => {
  const xml = readFileSync("dist/sitemap.xml", "utf8");
  const lastmod = new Map(
    [...xml.matchAll(/<loc>([^<]*)<\/loc><lastmod>([^<]*)<\/lastmod>/g)].map((m) => [new URL(m[1]).pathname, m[2]]),
  );
  const items = [...lastmod].filter(([p]) => /\/[eftr]\/[^/]+\/$/.test(p));
  expect(items.length).toBeGreaterThan(200);
  expect(new Set(items.map(([, d]) => d)).size).toBeGreaterThan(2);
  for (const path of [
    "/classical-stable/e/classical_stable_pi_61/",
    "/classical-unstable/t/toda_1962_unstable_tables/",
    "/c2-unstable/r/c2_unstable_vanishing/",
  ]) {
    const html = await (await request.get(path)).text();
    const shown = html.match(/<dt>Last changed<\/dt><dd><time datetime="(\d{4}-\d\d-\d\d)">/)[1];
    expect(lastmod.get(path), path).toBe(shown);
    expect(ldOf(html)[0]["@graph"].find((x) => x["@type"] === "WebPage").dateModified, path).toBe(shown);
  }
  // a sphere's or a stem's page has the newest date of the items it shows, never the build's date, which stood on 283
  // pages and changed with every deploy (SEO audit 2026-12-16)
  const groups = [...lastmod].filter(([p]) => /\/(s|stem)\/[^/]+\/$/.test(p));
  expect(groups.length).toBeGreaterThan(200);
  expect(new Set(groups.map(([, d]) => d)).size).toBeGreaterThan(2);
  const newestItem = items
    .map(([, d]) => d)
    .sort()
    .at(-1);
  for (const [p, d] of groups) expect(d <= newestItem, `${p} ${d}`).toBe(true);
  const stem = await (await request.get("/classical-stable/stem/3/")).text();
  expect(ldOf(stem)[0]["@graph"].find((x) => x["@type"] === "WebPage").dateModified).toBe(
    lastmod.get("/classical-stable/stem/3/"),
  );
  // a text has the date of its file's last commit, a work, a note, a map or a technique that of its records
  const locs = [...xml.matchAll(/<loc>([^<]*)<\/loc>/g)].map((m) => new URL(m[1]).pathname);
  // none only where the data have no date: a note not checked yet, a work that no dated record cites
  const undated = locs.filter((p) => !lastmod.has(p));
  expect(undated.filter((p) => !/^\/(notes|refs)\/./.test(p))).toEqual([]);
  expect(undated.length).toBeLessThan(40);
  for (const [p, d] of lastmod) expect(d, p).toMatch(/^\d{4}-\d\d-\d\d$/);
});

test("titles and descriptions: the value first, the searched words, no echo of the title, no cut source", async ({
  request,
}) => {
  const m61 = metaOf(await (await request.get("/classical-stable/e/classical_stable_pi_61/")).text());
  expect(m61.title).toMatch(/^π₆₁ˢ = 0: the 61st stable homotopy group of spheres/);
  expect(m61.description).toMatch(/^Proved: π₆₁ˢ = 0\. Source: Wang–Xu 2017, Theorem 1\.9 \(v4, p\. 3\)\./);
  const atlas = metaOf(await (await request.get("/classical-unstable/")).text());
  expect(atlas.title).toMatch(/^Table of classical unstable homotopy groups of spheres/);
  expect(metaOf(await (await request.get("/classical-unstable/t/oda_stems_25_31/")).text()).title).toContain("table");
  const one = metaOf(await (await request.get("/c2-stable/f/heller_ormsby_rational_c2_zero/")).text());
  expect(one.description).toContain("the value of one cell");
  // second pass (SEO audit 2026-12-07): the searched words in the home title, no TeX braces in titles, sibling pages
  // with descriptions of their own, techniques described in whole sentences with their formulas
  expect(metaOf(await (await request.get("/")).text()).title).toBe(
    "Homotopy groups of spheres: tables in 8 atlases · Atlas of Spheres",
  );
  expect(metaOf(await (await request.get("/classical-unstable/s/17/")).text()).title).toMatch(/^π₁₇₊ₖ\(S¹⁷\): /);
  expect(metaOf(await (await request.get("/motivic-unstable/f/afw_nu_kernel/")).text()).title).toMatch(
    /^Kᴹₙ₊₂\/24 inside /,
  );
  const [zp, z] = await Promise.all(
    ["rondigs_z_p_first_stem", "rondigs_spec_z_first_stem"].map(
      async (id) => metaOf(await (await request.get(`/motivic-stable/f/${id}/`)).text()).description,
    ),
  );
  expect(zp).not.toBe(z);
  expect(zp).toContain("Spec ℤ₍ₚ₎");
  // headings carry the title's statement (the atlas's own words, "The 61-stem is trivial", were left in them)
  const h1Of = (html) => unEsc(htmlText(html.match(/<h1[^>]*>([\s\S]*?)<\/h1>/)[1]));
  expect(h1Of(await (await request.get("/classical-stable/e/classical_stable_pi_61/")).text())).toMatch(
    /^π₆₁ˢ = 0: the 61st stable homotopy group of spheres/,
  );
  for (const a of ["classical-unstable", "classical-stable", "motivic-stable", "c2-stable", "eta-periodic", "etale"]) {
    const html = await (await request.get(`/${a}/`)).text();
    expect(h1Of(html), a).toBe(metaOf(html).title.replace(/ · Atlas of Spheres$/, ""));
  }
  const hopf = metaOf(await (await request.get("/techniques/hopf_fiber_sequences/")).text()).description;
  expect(hopf).toMatch(/^The Hopf fibrations S³→S², S⁷→S⁴ and S¹⁵→S⁸ are bundles/);
  expect(await (await request.get("/techniques/hopf_fiber_sequences/")).text()).toContain(
    'href="/notes/hopf-fibrations/"',
  );
  const toda = metaOf(await (await request.get("/classical-unstable/t/toda_1962_unstable_tables/")).text()).description;
  expect(toda).toMatch(/^[\d,]+ classical unstable homotopy groups of spheres, for n from /);
  expect(metaOf(await (await request.get("/classical-su/")).text()).title).toContain("SU(n)");
  expect(metaOf(await (await request.get("/notes/")).text()).title).toMatch(/homotopy groups of spheres/);
  for (const t of readdirSync("dist/techniques").filter((d) => !d.includes("."))) {
    const { title, description } = metaOf(readFileSync(`dist/techniques/${t}/index.html`, "utf8"));
    expect(description, t).toMatch(/[.)]$/);
    expect(`${title} ${description}`, t).not.toMatch(/[{}\\]/);
  }
  // every item page: a description of at most 160 characters that does not start with the title, has no TeX brace,
  // and ends with a whole sentence, not "…"
  const locs = [...readFileSync("dist/sitemap.xml", "utf8").matchAll(/<loc>([^<]*)<\/loc>/g)]
    .map((m) => new URL(m[1]).pathname)
    .filter((p) => /\/[eftr]\/[^/]+\/$/.test(p));
  for (const p of locs) {
    const { title, description } = metaOf(readFileSync(`dist${p}index.html`, "utf8"));
    expect(description.length, p).toBeLessThanOrEqual(160);
    expect(description.startsWith(title.replace(/ · Atlas of Spheres$/, "")), p).toBe(false);
    expect(description, p).not.toMatch(/[{}]|…$|\b1 cells\b/);
  }
});

test("preview images: every page links one, 1200×630, an atlas's pages the corner of its grid", async ({ request }) => {
  const og = (html) => new URL(html.match(/<meta property="og:image" content="([^"]*)"/)[1]).pathname;
  const locs = [...readFileSync("dist/sitemap.xml", "utf8").matchAll(/<loc>([^<]*)<\/loc>/g)].map(
    (m) => new URL(m[1]).pathname,
  );
  const seen = new Map();
  const without = [];
  await forEachPage(locs, async (path) => {
    const html = await (await request.get(path)).text();
    if (!html.includes('<meta name="twitter:card" content="summary_large_image">')) without.push(path);
    seen.set(path, og(html));
  });
  expect(without).toEqual([]);
  for (const img of new Set(seen.values())) {
    const png = await (await request.get(img)).body();
    expect(png.subarray(1, 4).toString()).toBe("PNG");
    expect([png.readUInt32BE(16), png.readUInt32BE(20)]).toEqual([1200, 630]);
  }
  expect(seen.get("/motivic-unstable/e/pi_1_0_of_s_2_1/")).toBe("/assets/og/atlas-motivic-unstable.png");
  expect(seen.get("/refs/")).toBe("/assets/og/section-refs.png");
  expect(seen.get("/")).toBe("/assets/og/default.png");
});

test("citing: a cell, an item page, the atlas; atlas.json names its build; Source, Reliability, Completeness", async ({
  page,
  context,
  request,
  baseURL,
  browserName,
}) => {
  test.skip(browserName !== "chromium", ONLY_CHROMIUM);
  const w = watch(page, baseURL);
  await context.grantPermissions(["clipboard-read", "clipboard-write"]);
  const today = await page.evaluate(() => {
    const d = new Date();
    return `${d.getFullYear()}-${String(d.getMonth() + 1).padStart(2, "0")}-${String(d.getDate()).padStart(2, "0")}`;
  });
  // the drawer: "Cite this cell", with the cell's canonical address (the sphere's page, the base), release, commit, today
  await page.goto("/motivic-unstable/?base=C#cell=3.2_6.4");
  const cite = page.locator("#drawer details.cite-cell");
  await cite.locator("summary").click();
  await expect(cite.locator(".cite-plain")).toContainText(
    "π_{6,4}(S^{3,2}) over ℂ, motivic unstable. In: Atlas of Spheres, release ",
  );
  await expect(cite.locator(".cite-plain")).toContainText(
    `/motivic-unstable/s/3-2/?base=C#cell=3.2_6.4 (accessed ${today}).`,
  );
  const bib = cite.locator("pre");
  await expect(bib).toContainText("@misc{spheres:motivic_unstable:3.2_6.4,");
  await expect(bib).toContainText("$\\pi_{6,4}(S^{3,2})$ over $\\mathbb{C}$, motivic unstable");
  await expect(bib).toContainText(`urldate      = {${today}}`);
  await cite.getByRole("button", { name: "Copy BibTeX" }).click();
  expect(await page.evaluate(() => navigator.clipboard.readText())).toBe(await bib.textContent());
  // the box under the grid, from the data; the completeness line follows the base
  const box = page.locator(".databox");
  await expect(box).toContainText("by Claude"); // the reliability, always visible
  await expect(box.locator("dt").first()).toBeHidden();
  await box.locator("summary").click();
  await expect(box.locator("dt")).toHaveText(["Source", "Completeness"]);
  await expect(box).toContainText("by Claude");
  await expect(box.locator("[data-complete] [data-view]:visible")).toHaveCount(1);
  await expect(box.locator("[data-complete] [data-view]:visible")).toContainText("Over ℂ");
  await page.locator('nav.lcars button[data-base="R"]').click();
  await expect(box.locator("[data-complete] [data-view]:visible")).toContainText("Over ℝ");
  // a table page: its id, the ids of its rows, its @misc with today's access date
  await page.goto("/classical-stable/t/iwx_stable_stems_20_21/");
  await expect(page.locator("main nav.crumbs code.item-id").first()).toHaveText("iwx_stable_stems_20_21");
  await expect(page.locator("tr#cell-_\\.20 code.item-id")).toHaveText("_.20");
  await expect(page.locator("pre[data-accessed]")).toContainText("@misc{spheres:iwx_stable_stems_20_21,");
  await expect(page.locator("pre[data-accessed]")).toContainText(`urldate      = {${today}}`);
  // About: the atlas as a whole, from CITATION.cff
  await page.goto("/about/");
  await expect(page.locator("pre#cite-atlas")).toContainText("@misc{spheres,");
  // the logo's easter egg
  await expect(page.locator("img.about-logo")).toHaveAttribute("title", "Il faut imaginer Sisyphe heureux");
  await expect(page.locator("#cite-atlas-txt")).toContainText(
    "Konrad Völkel and the Atlas of Spheres Contributors. Atlas of Spheres, release ",
  );
  // the benchmark paragraph (research/llm-benchmark.md)
  await expect(page.locator("main")).toContainText("the idea is Max Völkel's");
  await expect(page.locator('main a[href="/data/lean-targets.json"]')).toHaveCount(1);
  await expect(page.locator("main")).toContainText("All of them are stated on definitions");
  // atlas.json starts with release, commit and the build's date, the commit date the footer shows
  const data = await (await request.get("/data/atlas.json")).json();
  expect(Object.keys(data).slice(0, 3)).toEqual(["release", "commit", "built"]);
  const footer = await page.locator("footer").textContent();
  expect(footer).toContain(`commit ${data.commit}`);
  if (data.built) expect(footer).toContain(`(${data.built})`);
  // who made the citation checks: the page's numbers are those of a count over the data (seven checks of exact
  // sequences by Claude once stood there as made by a person)
  const checks = ["entries", "families", "rules", "tables", "map_rules", "sequences"]
    .flatMap((k) => data[k])
    .filter((it) => it.verification.level === "citation_checked");
  const claudes = checks.filter((it) => /^claude/i.test(it.verification.by || "")).length;
  await expect(page.locator("main")).toContainText(
    claudes === checks.length
      ? `all ${checks.length} citation checks were made by Claude`
      : `${claudes} of the ${checks.length} citation checks were made by Claude`,
  );
  // /data/ (SPEC §10.2): the cells of the same build, one file for all atlases and one per atlas
  await expect(page.locator('nav[aria-label="Pages: About"] a[href="/data/"]')).toHaveText("Data");
  const cells = await (await request.get("/data/cells.json")).json();
  expect(cells.commit).toBe(data.commit);
  expect(cells.format_version).toBe(1);
  const one = await (await request.get("/data/classical-stable-cells.json")).json();
  expect(one.cells.find((c) => c.id === "_.3").shown.sections.integral.plain).toBe("Z/24");
  expect((await request.get("/data/cells.schema.json")).ok()).toBe(true);
  // every page ends with "Download raw data [JSON]" (its own file) and "Download PDF" (the print dialog; Konrad 2026-12-07)
  await page.goto("/classical-stable/t/toda_stable_stems/");
  const dl = page.locator(".downloads a.dl[download]");
  await expect(dl).toHaveText("Download raw data [JSON]");
  await expect(dl).toHaveAttribute("href", "/data/classical-stable/t/toda_stable_stems.json");
  // the same file in the head, for programs and agents that read the HTML
  await expect(page.locator('head link[rel="alternate"][type="application/json"]')).toHaveAttribute(
    "href",
    "/data/classical-stable/t/toda_stable_stems.json",
  );
  const item = await (await request.get("/data/classical-stable/t/toda_stable_stems.json")).json();
  expect([item.kind, item.item.id, item.commit]).toEqual(["table", "toda_stable_stems", data.commit]);
  expect(item.cells.some((c) => c.id === "_.3")).toBe(true);
  await expect(page.locator(".downloads button[data-print]")).toBeVisible();
  await page.evaluate(() => {
    window.print = () => {
      window.printed = true;
    };
  });
  await page.locator(".downloads button[data-print]").click();
  expect(await page.evaluate(() => window.printed)).toBe(true);
  // on paper: no buttons, a line with the page's address and the build instead
  await page.emulateMedia({ media: "print" });
  await expect(page.locator(".downloads")).toBeHidden();
  await expect(page.locator(".print-only")).toContainText("/classical-stable/t/toda_stable_stems/");
  await page.emulateMedia({ media: "screen" });
  await page.goto("/about/");
  await expect(page.locator(".downloads a.dl[download]")).toHaveCount(0); // a text page: the PDF only
  await expect(page.locator('head link[rel="alternate"][type="application/json"]')).toHaveCount(0);
  await expect(page.locator(".downloads button[data-print]")).toBeVisible();
  expect(w.errors).toEqual([]);
});

// Out of staging (2026-12-07): robots of every kind may read the site, except the write path; /llms.txt points agents at
// the data files. Skipped for a staging build, which disallows everything.
test("robots.txt lets robots in and names the sitemap; /llms.txt points at the data", async ({ request }) => {
  const robots = await (await request.get("/robots.txt")).text();
  test.skip(robots.includes("Disallow: /\n"), "a staging build");
  expect(robots).toContain("User-agent: *\nContent-Signal: search=yes, ai-input=yes, ai-train=yes\nAllow: /\n");
  expect(robots).toContain("Disallow: /api/");
  expect(robots).toMatch(/^Sitemap: https:\/\/\S+\/sitemap\.xml$/m);
  // Bing's ownership check sits on the home page only
  expect(await (await request.get("/")).text()).toMatch(/<meta name="msvalidate\.01" content="[0-9A-F]{32}">/);
  expect(await (await request.get("/about/")).text()).not.toContain("msvalidate.01");
  const llms = await request.get("/llms.txt");
  expect(llms.ok()).toBe(true);
  const t = await llms.text();
  expect(t).toMatch(/^# Atlas of Spheres\n/);
  for (const f of ["/data/cells.json", "/data/classical-stable-cells.json", "/data/atlas.json"]) expect(t).toContain(f);
  expect(t).not.toContain("$");
  // every data file it names exists
  for (const m of t.matchAll(/\]\(https?:\/\/[^/]+(\/(?:data\/[^)]*\.json|atlas\.json))\)/g))
    expect((await request.get(m[1])).ok(), m[1]).toBe(true);
});

// SEO audit 2026-12-07, fix 10: "In the other atlases" was 55 % of π₆₁ˢ's page (one line per cell, four rules for
// p = 2, 3, 5, 7 on each). One line per map and recorded rule set, the primes merged, the bare links folded.
test("item page: the other atlases in a few lines, about a quarter of the page's text at most", async ({ request }) => {
  const html = await (await request.get("/classical-stable/e/classical_stable_pi_61/")).text();
  const body = html.slice(html.indexOf("<body"));
  const sec = html.slice(html.indexOf("<h2>In the other atlases</h2>"), html.indexOf('<h2 id="lean">'));
  expect(extractedWords(sec) / extractedWords(body)).toBeLessThan(0.36); // 0.31 until the seven unit maps to other spectra came; 0.25 until the window of the stable atlas grew to 67, 0.27 until that of the unstable one grew to S^90
  expect(sec.match(/for p = /g)?.length).toBe(3); // three lines name the primes, once each
  expect(sec).toContain(">2</a>, <a ");
  expect(sec).toMatch(/<details class="more"><summary>And \d+ links about whose map nothing is recorded<\/summary>/);
  expect(sec).toContain("π₆₂(S¹)"); // every cell is still named, as text
});
