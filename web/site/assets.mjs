// The files that a browser may keep for good: the scripts and the style sheet in one folder, the fonts and KaTeX's style
// sheet in another, each with a hash of its content in its name (SPEC §13.23). They are below /assets/data/, as the grids'
// data are: the server lets a browser keep everything there without asking again. In one folder together, the scripts go on
// importing each other by their plain names.
import { createHash } from "node:crypto";
import { cpSync, mkdirSync, readdirSync, readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { styleSheet } from "../lib/stylesheet.mjs";
import { ROOT } from "./config.mjs";

const ASSETS = join(ROOT, "web/assets");
const FONTS = join(ASSETS, "fonts");
const KATEX = join(ROOT, "node_modules/katex");
const filesOf = (dir, wanted) => readdirSync(dir).filter(wanted).sort();
/** A folder: [name in it, where it comes from, or its content]. Its name has a hash of all of them. */
function folder(stem, entries) {
  const hash = createHash("sha256");
  const files = entries.map(([name, from, content = readFileSync(from)]) => {
    hash.update(name).update(content);
    return [name, content];
  });
  return { path: `/assets/data/${stem}.${hash.digest("hex").slice(0, 12)}`, files };
}

// KaTeX's stylesheet with font-display: swap instead of block (SEO audit 2026-12-07: with block, formulas stay
// invisible until their font is loaded); check.mjs fails if a `block` is left.
const katexCss = readFileSync(join(KATEX, "dist/katex.min.css"), "utf8").replace(
  /font-display:\s*block/g,
  "font-display:swap",
);
const fonts = folder("fonts", [
  // the text fonts with their licence; subset.sh, which cuts them, stays here
  ...filesOf(FONTS, (f) => !f.endsWith(".sh")).map((f) => [f, join(FONTS, f)]),
  ["katex/katex.min.css", null, Buffer.from(katexCss)],
  ["katex/LICENSE.txt", join(KATEX, "LICENSE")],
  ...filesOf(join(KATEX, "dist/fonts"), () => true).map((f) => [`katex/fonts/${f}`, join(KATEX, "dist/fonts", f)]),
]);
export const FONT_DIR = fonts.path;
// the parts of the style sheet name the fonts by their plain addresses
const css = styleSheet()
  .replaceAll('url("/assets/fonts/', `url("${FONT_DIR}/`)
  .replaceAll('url("/assets/katex/', `url("${FONT_DIR}/katex/`);
const site = folder("site", [
  ...filesOf(ASSETS, (f) => f.endsWith(".js")).map((f) => [f, join(ASSETS, f)]),
  ["style.css", null, Buffer.from(css)],
  ["nojs.css", join(ASSETS, "nojs.css")],
  ["logo-mark.svg", join(ASSETS, "logo-mark.svg")],
]);
export const SITE_DIR = site.path;

export function writeAssets(out) {
  for (const { path, files } of [fonts, site])
    for (const [name, content] of files) {
      mkdirSync(join(out, path, name, ".."), { recursive: true });
      writeFileSync(join(out, path, name), content);
    }
  // the pages of the submission service (service/httputil.py) do not know the hash
  writeFileSync(join(out, "assets/style.css"), css);
  for (const f of [
    "favicon.svg",
    "favicon.ico",
    "logo.svg",
    "logo-mark.svg",
    "apple-touch-icon.png",
    "icon-512.png",
    "logo-1024.png",
  ])
    cpSync(join(ASSETS, f), join(out, "assets", f));
}
