// The atlas pages and, in a paged atlas, one page per sphere.
import { asciiTex } from "../../lib/groups.mjs";
import { B } from "../bundle.mjs";
import { newestDate } from "../item-search.mjs";
import { metaText } from "../text.mjs";
import { atlasPath, atlasWords, kindOf } from "../links.mjs";
import { defaultPage, PAGE_VALUES } from "../console.mjs";
import { atlasCanon, atlasDesc, atlasHead, atlasTitle, valueCount } from "../group-index.mjs";
import { atlasDataset, breadcrumbs, pageGraph } from "../jsonld.mjs";
import { defaultTrail, page } from "../frame.mjs";
import { explorerBody } from "../explorer.mjs";

/** The newest date of the items with a value in some cells. */
const cellsDate = (cells) =>
  newestDate(cells.flatMap((c) => c.cands.map((x) => kindOf(x.root || x.origin_id)[1])).filter(Boolean));
for (const a of B.atlases) {
  for (const pg of a.pages) {
    if (!a.paged) continue;
    const sphere = metaText(pg.sphere_tex);
    const n = valueCount(pg);
    const known = PAGE_VALUES.get(`${a.id}#${pg.key}`);
    const pgTitle = `Homotopy groups of ${sphere}, ${atlasWords(a.id)}`;
    const pgDesc =
      `The ${atlasWords(a.id)} homotopy groups of ${sphere}${a.bases.length > 1 ? " over each base" : ""}: ` +
      (n
        ? `${known.whole} with a value${known.part ? `, ${known.part} known in part` : ""}, each with its status and source.`
        : "nothing catalogued yet beyond the vanishing range, and what the maps to other atlases say.");
    const changed = cellsDate(pg.cells);
    page(`${atlasPath(a.id)}s/${pg.key}/`, {
      title: pgTitle,
      lastmod: changed,
      description: pgDesc,
      body: explorerBody(a, pg, false),
      script: true,
      // nothing beyond the vanishing range: kept for readers, out of search and the sitemap (Konrad 2026-12-07)
      noindex: n === 0,
      ld: pageGraph({
        path: `${atlasPath(a.id)}s/${pg.key}/`,
        title: pgTitle,
        description: pgDesc,
        modified: changed,
        atlas: a.id,
        trail: [
          ["Atlases", "/"],
          [atlasHead(a.id), atlasCanon(a.id)],
          [sphere, null],
        ],
        about: {
          "@type": "Thing",
          name: `homotopy groups of ${sphere}`,
          alternateName: asciiTex(`\\pi_*(${pg.sphere_tex})`),
        },
      }),
    });
  }
  const pg = defaultPage(a);
  page(atlasPath(a.id), {
    title: atlasTitle(a.id),
    description: atlasDesc(a),
    lastmod: cellsDate(a.pages.flatMap((x) => x.cells)),
    body: explorerBody(a, pg, true),
    script: true,
    canonical: atlasCanon(a.id),
    ld: { "@graph": [atlasDataset(a), breadcrumbs(defaultTrail(atlasPath(a.id), atlasTitle(a.id)))] },
  });
}
