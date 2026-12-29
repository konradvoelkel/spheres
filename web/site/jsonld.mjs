// Structured data (schema.org): breadcrumbs, web pages, the atlases as datasets.
import { existsSync, statSync } from "node:fs";
import { dirname, join } from "node:path";
import { BUNDLE, DATA_DIR, env, ORIGIN, SITE } from "./config.mjs";
import { descText, plainLabel, sizeText } from "./text.mjs";
import { ATLAS_ORDER, atlases, B, RELEASE, VDATE, VERSION } from "./bundle.mjs";
import { atlasCanon, atlasDesc, atlasHead } from "./group-index.mjs";

export const jsonLd = (data) =>
  '<script type="application/ld+json">' +
  JSON.stringify({ "@context": "https://schema.org", ...data }).replace(/</g, "\\u003c") +
  "</script>\n";
/** BreadcrumbList for a trail of [name, path] pairs; the last one is the page itself. */
export const breadcrumbs = (trail) => ({
  "@type": "BreadcrumbList",
  itemListElement: trail.map(([name, path], i) => ({
    "@type": "ListItem",
    position: i + 1,
    name: descText(name),
    ...(path ? { item: ORIGIN + path } : {}),
  })),
});

export const CC_BY = "https://creativecommons.org/licenses/by/4.0/";
export const atlasDatasetId = (aid) => `${ORIGIN}/#dataset-${aid}`;
// What a page says of the nodes it points to: the @id and enough to name them (Google resolves @id within one document;
// the full nodes are on the home page: SEO audit 2026-12-09).
export const personRef = () => ({ "@type": "Person", "@id": `${ORIGIN}/#author`, name: env.SITE_AUTHOR });
/** Who made the data: the person and the groups among the authors of CITATION.cff (the contributors). */
export const creatorsRef = () => [
  personRef(),
  ...B.citation.authors.filter((a) => !a.given).map((a) => ({ "@type": "Organization", name: a.family })),
];
export const siteRef = () => ({ "@type": "WebSite", "@id": `${ORIGIN}/#website`, name: SITE, url: `${ORIGIN}/` });
/** What the site is, for the home page and wherever the site's Dataset is named. */
export const SITE_DESC =
  "Homotopy groups of spheres across homotopy theories: motivic, classical, equivariant, étale, unstable and " +
  "stable, with sources at theorem level.";
export const SITE_DATASET_DESC =
  SITE_DESC + " Values, hypotheses, references with theorem locators, techniques, and the maps between the atlases.";
// Google checks a Dataset wherever it stands, inside another node too: without a description it is an error, without
// creator and licence a warning (Search Console, 2026-12-16: 357 pages). check.mjs asks for all three.
const datasetRef = (id, name, url, description) => ({
  "@type": "Dataset",
  "@id": id,
  name,
  url,
  description,
  creator: creatorsRef(),
  license: CC_BY,
});
const siteDatasetRef = () => datasetRef(`${ORIGIN}/#dataset`, SITE, `${ORIGIN}/`, SITE_DATASET_DESC);
export const atlasDatasetRef = (aid) =>
  datasetRef(atlasDatasetId(aid), `${SITE}: ${atlasHead(aid)}`, `${ORIGIN}${atlasCanon(aid)}`, atlasDesc(atlases[aid]));
/** Version and date of the data: the release or the commit it was built from. */
export const datasetVersion = (modified = VDATE) => ({
  version: RELEASE || VERSION,
  ...(modified ? { dateModified: modified } : {}),
});
/** A file of the site as a DataDownload with its name and size; null where there is no such file. */
export function download(href, name) {
  // atlas.json lies beside the bundle until write.mjs copies it to /data/
  const file = [DATA_DIR, dirname(BUNDLE)].map((d) => join(d, href.slice("/data/".length))).find((f) => existsSync(f));
  if (!file) return null;
  return {
    "@type": "DataDownload",
    name: descText(name),
    encodingFormat: "application/json",
    contentUrl: ORIGIN + href,
    contentSize: sizeText(statSync(file).size),
  };
}
/** The graph of a page that is not an item: a WebPage (author, licence, the site and the atlas's Dataset it belongs to, what
 *  it is `about` with its plain-text spellings) next to its breadcrumbs. */
export const pageGraph = ({
  path,
  title,
  description,
  atlas,
  trail,
  about = null,
  parts = [],
  modified = null,
  author = null,
}) => ({
  "@graph": [
    {
      "@type": "WebPage",
      "@id": `${ORIGIN}${path}`,
      url: `${ORIGIN}${path}`,
      name: descText(title),
      description: descText(description),
      inLanguage: "en",
      isPartOf: [siteRef(), ...(atlas ? [atlasDatasetRef(atlas)] : []), ...parts],
      author: author ?? personRef(),
      license: CC_BY,
      ...(modified ? { dateModified: modified } : {}),
      ...(about ? { about } : {}),
    },
    breadcrumbs(trail),
  ],
});
/** An atlas as a schema.org Dataset (Google Dataset Search): its cells file, CC BY 4.0, a part of the site's Dataset.
 *  The same node sits in the home page's hasPart; the author is referenced by @id (the home page defines it). */
export const atlasDataset = (a) => ({
  ...atlasDatasetRef(a.id),
  ...datasetVersion(),
  keywords: ["homotopy groups", plainLabel(a.label)],
  isAccessibleForFree: true,
  inLanguage: "en",
  isPartOf: siteDatasetRef(),
  distribution: [download(`/data/${a.path}-cells.json`, `${atlasHead(a.id)}: every cell with its values and sources`)],
});
/** The atlas's datasets as a DataCatalog, for /data/. */
export const dataCatalog = () => ({
  "@type": "DataCatalog",
  "@id": `${ORIGIN}/data/#catalog`,
  name: `${SITE}: data`,
  url: `${ORIGIN}/data/`,
  description: SITE_DATASET_DESC,
  creator: creatorsRef(),
  license: CC_BY,
  dataset: [siteDatasetRef(), ...ATLAS_ORDER.map(atlasDatasetRef)],
});
