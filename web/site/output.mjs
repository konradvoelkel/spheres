// What the build collects before anything is written: the pages, other files, and the data modules of the explorer.
import { createHash } from "node:crypto";

// ---------- data modules ----------
// The explorer's data (the cells of a grid, the console's previews) is not in the page but in a file of its own
// beside app.js, assets/data/<name>.<hash>.js (M10 "pages of sane size", Konrad 2026-12-06): `/` and the classical
// unstable atlas share one, and a reader's browser keeps it between pages. The name carries a hash of the content, so
// a cached copy is never stale. An ES module rather than JSON: the server's CSP (connect-src 'none' while the write
// path is off) forbids fetch, and import() needs only script-src 'self'. app.js finds it relative to itself.
export const DATA = new Map();
export function dataModule(stem, obj) {
  const text = `export default ${JSON.stringify(obj)};\n`;
  const name = `${stem.replace(/[^\w-]/g, "_")}.${createHash("sha256").update(text).digest("hex").slice(0, 12)}.js`;
  DATA.set(name, text);
  return name;
}
// No HTML page above this (M10); the build fails otherwise.
export const MAX_PAGE_BYTES = 2 * 1024 * 1024;

export const pages = new Map();
// What the checks and the sitemap need to know of each page.
export const pageMeta = new Map();

export const writeLater = []; // [path under the site root, contents]: files that are not pages
