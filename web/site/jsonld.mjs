// Structured data (schema.org): breadcrumbs, web pages, the atlases as datasets.
import { env, ORIGIN, SITE } from "./config.mjs";
import { descText } from "./text.mjs";
import { atlasCanon, atlasDesc, atlasHead } from "./group-index.mjs";

export const jsonLd = (data) =>
  `<script type="application/ld+json">` +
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
export const siteRef = () => ({ "@type": "WebSite", "@id": `${ORIGIN}/#website`, name: SITE, url: `${ORIGIN}/` });
const siteDatasetRef = () => ({ "@type": "Dataset", "@id": `${ORIGIN}/#dataset`, name: SITE, url: `${ORIGIN}/` });
export const atlasDatasetRef = (aid) => ({
  "@type": "Dataset",
  "@id": atlasDatasetId(aid),
  name: `${SITE}: ${atlasHead(aid)}`,
  url: `${ORIGIN}${atlasCanon(aid)}`,
});
/** The graph of a page that is not an item: a WebPage (author, licence, the site and the atlas's Dataset it belongs to, what
 *  it is `about` with its plain-text spellings) next to its breadcrumbs. */
export const pageGraph = ({ path, title, description, atlas, trail, about = null, parts = [] }) => ({
  "@graph": [
    {
      "@type": "WebPage",
      "@id": `${ORIGIN}${path}`,
      url: `${ORIGIN}${path}`,
      name: descText(title),
      description: descText(description),
      inLanguage: "en",
      isPartOf: [siteRef(), ...(atlas ? [atlasDatasetRef(atlas)] : []), ...parts],
      author: personRef(),
      license: CC_BY,
      ...(about ? { about } : {}),
    },
    breadcrumbs(trail),
  ],
});
/** An atlas as a schema.org Dataset (Google Dataset Search): its cells file, CC BY 4.0, a part of the site's Dataset.
 *  The same node sits in the home page's hasPart; the author is referenced by @id (the home page defines it). */
export const atlasDataset = (a) => ({
  "@type": "Dataset",
  "@id": atlasDatasetId(a.id),
  name: `${SITE}: ${atlasHead(a.id)}`,
  url: `${ORIGIN}${atlasCanon(a.id)}`,
  description: atlasDesc(a),
  creator: personRef(),
  license: CC_BY,
  isAccessibleForFree: true,
  inLanguage: "en",
  isPartOf: siteDatasetRef(),
  distribution: [
    { "@type": "DataDownload", encodingFormat: "application/json", contentUrl: `${ORIGIN}/data/${a.path}-cells.json` },
  ],
});
