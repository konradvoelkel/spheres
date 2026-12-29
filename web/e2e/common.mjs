// What the browser tests share.
import { existsSync } from "node:fs";
import { htmlText } from "../assets/grid-core.js";

export const OWN = (u, base) => new URL(u).host === new URL(base).host;

export function watch(page, baseURL) {
  const foreign = [];
  const errors = [];
  page.on("request", (r) => {
    if (!OWN(r.url(), baseURL)) foreign.push(r.url());
  });
  page.on("pageerror", (e) => errors.push(String(e)));
  page.on("console", (m) => {
    // Firefox reports a font that the next page cut off
    if (m.type() === "error" && !m.text().includes("downloadable font")) errors.push(m.text());
  });
  return { foreign, errors };
}

// Over every page of the site (1,300), 16 at a time: one after the other runs into the time limit on a busy machine.
export async function forEachPage(paths, visit) {
  const todo = [...paths];
  await Promise.all(
    Array.from({ length: 16 }, async () => {
      while (todo.length) await visit(todo.shift());
    }),
  );
}

// SEO audit 2026-12-07, fixes 7–9: schema.org for the dataset and the items, dates of their own, titles and
// descriptions that say what a page answers.
export const ldOf = (html) =>
  [...html.matchAll(/<script type="application\/ld\+json">([\s\S]*?)<\/script>/g)].map((m) => JSON.parse(m[1]));

export const unEsc = (s) =>
  s
    .replace(/&quot;/g, '"')
    .replace(/&#39;/g, "'")
    .replace(/&lt;/g, "<")
    .replace(/&gt;/g, ">")
    .replace(/&amp;/g, "&");

export const metaOf = (html) => ({
  title: unEsc(html.match(/<title>([^<]*)<\/title>/)[1]),
  description: unEsc(html.match(/<meta name="description" content="([^"]*)"/)[1]),
});

// The tests run in Chromium. For Firefox and WebKit (`--browser=…`, CONTRIBUTING.md): what only Chromium lets a test do.
export const ONLY_CHROMIUM = "reads the clipboard or the fonts used, which only Chromium allows";

// "Comes early": it starts on the first screen, 812 px high on the phone and 800 px on the desktop. The limit was 700 px until 2026-12-23; the fonts of
// GitHub's runner are wider, and there 706 to 744 px failed seven times with nothing wrong (research/fast-ci.md §2).
export const FIRST_SCREEN = 780;

// ---------- write path (SPEC §11); local dev server only ----------
export const LIVE = !!process.env.SMOKE_BASE_URL;

// The marks "proved in Lean" come from the axiom audit (build/lean-audit.json, written by the Lean build; the build copies
// it into dist/). CI's site job has no Lean build, so its tree has no audit and the tests of those marks skip there;
// check.sh and the live site have it.
export const NO_AUDIT = !LIVE && !existsSync("dist/data/lean-audit.json");

export const NO_AUDIT_WHY = "no Lean audit in this build (build/lean-audit.json comes from the Lean build)";

// ---------- the pull-request path and the Lean sources (docs/DECISIONS.md) ----------
// The repository is public since 2026-12-08: site/site.env sets PUBLIC_REPO, so /contribute/ and About offer pull
// requests and every Lean statement links its source. A second tree built with PUBLIC_REPO empty links nothing.
export const REPO_URL = "https://github.com/konradvoelkel/spheres";

// The words of a page as a text extractor takes them from the HTML: every element's text, folded or visually hidden
// ones included, without KaTeX's TeX annotations, scripts and templates.
export const extractedWords = (html) =>
  htmlText(html, { gap: " ", skip: ["annotation", "script", "style", "template"] })
    .split(/\s+/)
    .filter(Boolean).length;
