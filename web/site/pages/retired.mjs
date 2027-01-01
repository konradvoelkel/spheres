// The addresses of items that left the data because others replace them (SPEC §9.15, "Addresses stay"): a page that names the new item and
// forwards, with the anchor of a cell. A family that two others replace links both, does not forward, and keeps a data file
// that names them. The build fails if a retired id is in use again or its replacement is gone.
import { mkdirSync, writeFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { families, LEAN_PAGE, tables } from "../bundle.mjs";
import { DATA_DIR, ORIGIN, OUT } from "../config.mjs";
import { atlasPath, itemUrl, titleHtml } from "../links.mjs";
import { page } from "../frame.mjs";

/** The retired table with its title, its atlas, and the item that has its cells now. */
const RETIRED = [
  [
    "thomeier_near_stable_orders_38_87",
    "the table of orders near the stable range (Thomeier)",
    "classical_unstable",
    "near_stable_groups_stems_35_87",
  ],
  [
    "toda_2003_3_primary_orders_58_78",
    "the table of 3-primary orders, stems 58–78 (Toda)",
    "classical_unstable",
    "toda_2003_3_primary_stems_58_79",
  ],
  [
    "r_stems_adams_8_11_orders",
    "the table of orders of stable stems over ℝ (Belmont–Isaksen)",
    "motivic_stable",
    "r_stems_adams_8_11",
  ],
];

for (const [old, title, aid, now] of RETIRED) {
  if (tables[old]) throw new Error(`retired id ${old} is in use again`);
  if (!tables[now]) throw new Error(`${now}, which replaces ${old}, is not in the data`);
  for (const sub of LEAN_PAGE.has(now) ? ["", "lean/"] : [""])
    page(`${atlasPath(aid)}t/${old}/${sub}`, {
      title: `Replaced${sub ? " (Lean)" : ""}: ${title}`,
      description:
        "This table gave only the orders of these groups. The groups have replaced it; the page forwards to the table that has them.",
      canonical: `${itemUrl(now)}${sub}`,
      noindex: "follow",
      body:
        `<h1>This table has been replaced</h1><p>It gave only the orders of these groups. The groups are now in ` +
        `<a href="${itemUrl(now)}${sub}">${titleHtml(tables[now])}</a>.</p>` +
        `<template id="moved" data-page="${itemUrl(now)}${sub}"></template>`,
    });
}

/** The retired family with its title, its atlas, and the families that together have its cells now. */
const RETIRED_FAMILIES = [
  [
    "pi1_s1_gm_open",
    "first homotopy groups of S¹∧𝔾ₘ∧ⁱ in characteristic 2",
    "motivic_unstable",
    ["pi1_s1_gm_even", "pi1_s1_gm_odd"],
  ],
];

for (const [old, title, aid, now] of RETIRED_FAMILIES) {
  if (families[old]) throw new Error(`retired id ${old} is in use again`);
  for (const id of now) if (!families[id]) throw new Error(`${id}, which replaces ${old}, is not in the data`);
  const path = `${atlasPath(aid)}f/${old}`;
  // the data file keeps its address too (before the page, which links it)
  const json = `${JSON.stringify({ id: old, replaced_by: now.map((id) => ({ id, page: `${ORIGIN}${itemUrl(id)}` })) }, null, 2)}\n`;
  for (const root of [DATA_DIR, join(OUT, "data")]) {
    const file = join(root, `${path.slice(1)}.json`);
    mkdirSync(dirname(file), { recursive: true });
    writeFileSync(file, json);
  }
  page(`${path}/`, {
    title: `Replaced: ${title}`,
    description: "This open entry has been replaced by two families that give the value over every field.",
    noindex: "follow",
    body:
      `<h1>This entry has been replaced</h1><p>It recorded the sheaf as unknown. Two families now give it over every ` +
      `field:</p><ul>${now.map((id) => `<li><a href="${itemUrl(id)}">${titleHtml(families[id])}</a></li>`).join("")}</ul>`,
  });
}
