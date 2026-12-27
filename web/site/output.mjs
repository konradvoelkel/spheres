// What the build makes: the pages, other files, and the data modules of the explorer. Pages and data modules go to
// the disk at once, into <out>.part, which write.mjs puts in the place of <out> when all are there: kept as strings to the
// end they were most of the build's memory (350 MB of text, two bytes a character), and a build that fails leaves the old tree.
import { createHash } from "node:crypto";
import { appendFileSync, mkdirSync, rmSync, writeFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { OUT } from "./config.mjs";

export const PART = `${OUT}.part`;
rmSync(PART, { recursive: true, force: true });
function put(file, ...parts) {
  mkdirSync(dirname(join(PART, file)), { recursive: true });
  writeFileSync(join(PART, file), "");
  for (const text of parts) appendFileSync(join(PART, file), text);
}

// ---------- data modules ----------
// The explorer's data (the cells of a grid) is not in the page but in a file of its own beside app.js,
// assets/data/<name>.<hash>.js (M10 "pages of sane size", Konrad 2026-12-06): `/` and the classical
// unstable atlas share one, and a reader's browser keeps it between pages. The name carries a hash of the content, so
// a cached copy is never stale. An ES module rather than JSON: the server's CSP (connect-src 'none' while the write
// path is off) forbids fetch, and import() needs only script-src 'self'. app.js finds it relative to itself.
export const DATA = new Set(); // their names
export function dataModule(stem, obj) {
  const text = ["export default ", JSON.stringify(obj), ";\n"]; // not joined: the largest has 23 MB
  const hash = createHash("sha256");
  for (const part of text) hash.update(part);
  const name = `${stem.replace(/[^\w-]/g, "_")}.${hash.digest("hex").slice(0, 12)}.js`;
  if (!DATA.has(name)) put(join("assets/data", name), ...text);
  DATA.add(name);
  return name;
}
// No HTML page above this (M10); the build fails otherwise.
export const MAX_PAGE_BYTES = 2 * 1024 * 1024;

export const pages = new Set(); // their paths
export function writePage(path, html) {
  put(path === "/404/" ? "404.html" : join(path, "index.html"), html);
  pages.add(path);
}
// What the checks and the sitemap need to know of each page.
export const pageMeta = new Map();

export const writeLater = []; // [path under the site root, contents]: files that are not pages
