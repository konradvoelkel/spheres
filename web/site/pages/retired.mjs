// The addresses of items that left the data because others replace them (SPEC §13.50, "Addresses stay"): a page that names the new item and
// forwards, with the anchor of a cell. The build fails if a retired id is in use again or its replacement is gone.
import { LEAN_PAGE, tables } from "../bundle.mjs";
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
