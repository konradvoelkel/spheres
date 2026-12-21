// Raster renderings of the logo, drawn by a browser from the SVGs that scripts/logo.py writes:
//   web/assets/apple-touch-icon.png   180×180, logo-mark.svg on white (iOS home screens fill transparency with black)
//   web/assets/icon-512.png           512×512, logo-mark.svg on white (a large square icon, for anything that wants one)
//   web/assets/logo-1024.png          1024×1024, the full logo.svg on white, square (the repository's avatar)
//   web/assets/favicon.ico            32×32, favicon.svg as a PNG inside an ICO: browsers and crawlers ask for
//                                     /favicon.ico whatever the page names (SEO audit 2026-12-16); served at the root
// The PNGs are committed (the server has no browser); web/build.mjs copies them.
//
//   node web/icons.mjs            # draw them, write web/assets/ and web/assets/icons.json
//   node web/icons.mjs --check    # fail if the SVGs or this file changed since the PNGs were drawn (no drawing)

import { chromium } from "@playwright/test";
import { createHash } from "node:crypto";
import { readFileSync, writeFileSync } from "node:fs";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";

const ROOT = resolve(dirname(fileURLToPath(import.meta.url)), "..");
const ASSETS = join(ROOT, "web/assets");
const MANIFEST = join(ASSETS, "icons.json");
const CHECK = process.argv.includes("--check");
const sha = (s) => createHash("sha256").update(s).digest("hex").slice(0, 16);

// [output, source svg, size in px, padding as a fraction of the size]
const JOBS = [
  ["apple-touch-icon.png", "logo-mark.svg", 180, 0.1],
  ["icon-512.png", "logo-mark.svg", 512, 0.1],
  ["logo-1024.png", "logo.svg", 1024, 0.08],
  ["favicon.ico", "favicon.svg", 32, 0],
];

/** An ICO file holding one PNG image (allowed since Windows Vista, read by every browser). */
function icoOf(png, size) {
  const head = Buffer.alloc(22);
  head.writeUInt16LE(0, 0); // reserved
  head.writeUInt16LE(1, 2); // type: icon
  head.writeUInt16LE(1, 4); // one image
  head.writeUInt8(size % 256, 6); // width (0 means 256)
  head.writeUInt8(size % 256, 7); // height
  head.writeUInt8(0, 8); // no palette
  head.writeUInt8(0, 9); // reserved
  head.writeUInt16LE(1, 10); // colour planes
  head.writeUInt16LE(32, 12); // bits per pixel
  head.writeUInt32LE(png.length, 14); // size of the image
  head.writeUInt32LE(22, 18); // where it starts
  return Buffer.concat([head, png]);
}

const self = readFileSync(fileURLToPath(import.meta.url), "utf8");
const want = Object.fromEntries(JOBS.map(([out, src]) => [out, sha(readFileSync(join(ASSETS, src), "utf8") + self)]));

if (CHECK) {
  let have = {};
  try {
    have = JSON.parse(readFileSync(MANIFEST, "utf8"));
  } catch {
    /* no manifest yet */
  }
  const stale = JOBS.map(([out]) => out).filter((out) => have[out] !== want[out]);
  if (stale.length) {
    console.error(`icons.mjs --check: out of date: ${stale.join(", ")}; run node web/icons.mjs and commit the PNGs`);
    process.exit(1);
  }
  console.log(`icons.mjs --check: ${JOBS.length} raster icons up to date`);
  process.exit(0);
}

const browser = await chromium.launch();
const page = await browser.newPage({
  viewport: { width: 1024, height: 1024 },
  deviceScaleFactor: 1,
  colorScheme: "light",
});
for (const [out, src, size, pad] of JOBS) {
  const svg = readFileSync(join(ASSETS, src), "utf8");
  const inner = Math.round(size * (1 - 2 * pad));
  await page.setViewportSize({ width: size, height: size });
  await page.setContent(
    `<!doctype html><html><body style="margin:0;background:#fff;width:${size}px;height:${size}` +
      'px;display:flex;align-items:center;justify-content:center">\n' +
      `<img alt="" style="width:${inner}px;height:${inner}px;object-fit:contain" src="data:image/svg+xml;base64,` +
      `${Buffer.from(svg).toString("base64")}"></body></html>`,
  );
  await page.waitForFunction(() => document.querySelector("img").complete);
  const png = await page.screenshot({ clip: { x: 0, y: 0, width: size, height: size }, omitBackground: false });
  writeFileSync(join(ASSETS, out), out.endsWith(".ico") ? icoOf(png, size) : png);
  console.log(`icons.mjs: ${out} (${size}×${size}, from ${src})`);
}
await browser.close();
writeFileSync(MANIFEST, `${JSON.stringify(want, null, 2)}\n`);
