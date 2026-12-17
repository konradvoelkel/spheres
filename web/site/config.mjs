// The arguments, the paths and site.env.
import { dirname, join, relative, resolve, sep } from "node:path";
import { fileURLToPath } from "node:url";
import { existsSync, readFileSync } from "node:fs";

export const ROOT = join(dirname(fileURLToPath(import.meta.url)), "../..");
const arg = (k, d) => {
  const i = process.argv.indexOf(k);
  return i > 0 ? process.argv[i + 1] : d;
};
// Relative paths are taken from the repository root, absolute ones as they are.
export const BUNDLE = resolve(ROOT, arg("--bundle", "build/atlas-bundle.json"));
// /data/: the cells files and each page's raw data, written beside the bundle (scripts/export_cells.py, export_pages.py)
export const DATA_DIR = join(dirname(BUNDLE), "data");
export const OUT = resolve(ROOT, arg("--out", "dist"));
const ENVF = resolve(ROOT, arg("--env", "site/site.env"));
// OUT is deleted before writing: never the repository or a folder above it.
if ((ROOT + sep).startsWith(OUT + sep) || OUT === dirname(OUT))
  throw new Error(`--out ${OUT}: refusing to replace a folder that contains the repository`);

// ---------- configuration ----------
const readEnv = (f) =>
  Object.fromEntries(
    readFileSync(f, "utf8")
      .split("\n")
      .filter((l) => l.trim() && !l.trim().startsWith("#"))
      .map((l) => [l.slice(0, l.indexOf("=")).trim(), l.slice(l.indexOf("=") + 1).trim()]),
  );
// The imprint data (author, contact, postal address) lives in a gitignored file beside site.env (PLAYBOOK §3.10):
// site/site.local.env, or the file SITE_LOCAL_ENV names (the server's publisher: /etc/spheres/site.local.env).
// Copy site/site.local.env.example to start; the build stops without it.
const LOCALF = resolve(ROOT, arg("--local-env", process.env.SITE_LOCAL_ENV || "site/site.local.env"));
if (!existsSync(LOCALF))
  throw new Error(
    `${relative(ROOT, LOCALF)} is missing: copy site/site.local.env.example and fill in the imprint data`,
  );
export const env = { ...readEnv(ENVF), ...readEnv(LOCALF) };
for (const k of ["SITE_ORIGIN", "SITE_AUTHOR", "SITE_CONTACT", "SITE_ADDRESS", "STAGING"]) {
  if (!env[k]) throw new Error(`site.env: ${k} is missing or empty`);
}
if (!["0", "1"].includes(env.STAGING)) throw new Error("site.env: STAGING must be 0 or 1");
export const STAGING = env.STAGING === "1";
// The write path (SPEC §14) needs the server's /api and /mod and a CSP that allows them. A tree for a server
// without them (site/deploy.sh DEPLOY_MODE=files, while spheres_write is off) is built with SPHERES_WRITE=0:
// no vote buttons, no "Add information" links, and the three pages say the write path opens soon.
if (!["", "0", "1"].includes(process.env.SPHERES_WRITE ?? "")) throw new Error("SPHERES_WRITE must be 0 or 1");
export const WRITE = process.env.SPHERES_WRITE !== "0";
// The public repository (research/archive/going-public.md): empty while it is private, and then no page links it. Set, the
// site offers pull requests beside the form: a section on /contribute/ (with the write path off too) and on About.
export const REPO = (env.PUBLIC_REPO ?? "").replace(/\/$/, "");
if (REPO && !/^https:\/\/github\.com\/[\w.-]+\/[\w.-]+$/.test(REPO))
  throw new Error("site.env: PUBLIC_REPO must be empty or https://github.com/<owner>/<repo>");
export const ORIGIN = env.SITE_ORIGIN.replace(/\/$/, "");
// Bing Webmaster Tools' ownership check: a meta tag on the home page (site.env BING_SITE_VERIFICATION; Konrad 2026-12-07)
export const BING = (env.BING_SITE_VERIFICATION ?? "").trim();
if (BING && !/^[0-9A-F]{32}$/.test(BING)) throw new Error("site.env: BING_SITE_VERIFICATION must be 32 hex digits");
export const SITE = "Atlas of Spheres";
// The console's previews (SPEC §13.8): another atlas, base or view in the place of the grid while the pointer rests on its
// button. Off since 2026-12-17 (Konrad: more distracting than useful); without their data the browser's code shows none.
export const PREVIEWS = false;
