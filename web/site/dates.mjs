// When the content of a page last changed: the dates of the sitemap (SPEC §12.3). An item page has its own date
// (item-search.mjs); this module has the others. Two sources: the dates in the data (when an entry was added or last
// checked), and for a text or a table from a file the date of the last commit that changed the file.
import { execFileSync } from "node:child_process";
import { existsSync, readFileSync } from "node:fs";
import { join } from "node:path";
import { B, V } from "./bundle.mjs";
import { ROOT } from "./config.mjs";

/** The newest of some dates (YYYY-MM-DD); null where there is none. */
export const newest = (...dates) =>
  dates
    .flat(Infinity)
    .filter(Boolean)
    .map((d) => d.slice(0, 10))
    .sort()
    .at(-1) ?? null;
/** The newest date in some records of the data: added, or a check of the record or of one of its texts. */
export const dataDate = (records) =>
  newest(
    records.map((r) => [r.added, r.verification?.date, r.summary?.verification?.date, r.example?.verification?.date]),
  );

/** The commits that only format (.git-blame-ignore-revs): they change no page. */
function formatting(root) {
  const list = join(root, ".git-blame-ignore-revs");
  return new Set(existsSync(list) ? readFileSync(list, "utf8").match(/^[0-9a-f]{40}$/gm) : []);
}
/** file -> date of its last commit that did more than format. Empty without the whole history: a shallow clone would give every file the newest date. */
export function commitDates(root = ROOT) {
  const git = (...args) =>
    execFileSync("git", ["-C", root, ...args], {
      encoding: "utf8",
      maxBuffer: 1 << 28,
      stdio: ["ignore", "pipe", "ignore"],
    });
  const dates = new Map();
  try {
    if (git("rev-parse", "--is-shallow-repository").trim() !== "false") return dates;
    const skip = formatting(root);
    let day = null;
    for (const line of git(
      "log",
      "--format=%x01%H %cs",
      "--name-only",
      "--no-renames", // or a clone without old file contents fetches them one by one
      "--relative",
      "--",
      "web/content",
      "web/site/pages",
      "data/ext",
      "lean",
    ).split("\n"))
      if (line[0] === "\x01") {
        const [hash, date] = line.slice(1).split(" ");
        day = skip.has(hash) ? null : date;
      } else if (line && day && !(dates.get(line) >= day)) dates.set(line, day);
  } catch {
    // no git here: these pages have no date
  }
  return dates;
}
const COMMITTED = commitDates();
/** The newest commit on some files; a name that ends in "/" stands for all files below it. */
export const fileDate = (...names) =>
  newest(
    names.map((n) =>
      n.endsWith("/") ? [...COMMITTED].filter(([f]) => f.startsWith(n)).map(([, d]) => d) : COMMITTED.get(n),
    ),
  );

const ITEMS = [...B.entries, ...B.families, ...B.tables, ...B.rules];
const atlasDate = (aid) => dataDate(ITEMS.filter((it) => it.atlas === aid));
const all = dataDate([...ITEMS, ...B.map_rules, ...B.notes, ...B.problems, ...B.errata, ...B.element_tables]);
const content = (f) => fileDate(`web/content/${f}`);
const code = (...fs) => fs.map((f) => fileDate(`web/site/pages/${f}.mjs`)); // pages whose text stands in the program
const ext = (...fs) => fs.map((f) => fileDate(`data/ext/${f}`));
const byPath = Object.fromEntries(B.atlases.map((a) => [a.path, a.id]));

const DATES = {
  "/": () => all,
  "/refs/": () => all,
  "/tables/": () => dataDate(B.tables),
  "/techniques/": () => dataDate(V.techniques),
  "/notes/": () => newest(dataDate(B.notes), fileDate("web/content/essays/")),
  "/notes/history/works/": () => fileDate("web/content/essays/"),
  "/corrections/": () => newest(dataDate(B.errata), content("corrections.md")),
  "/maps/": () => dataDate([...B.map_rules, ...V.maps]),
  "/open/": () => dataDate(B.problems),
  "/open/solved/": () => dataDate(B.problems),
  "/open/groups/": () => all,
  "/about/ai/": () => content("about-ai.md"),
  "/new-results/": () => newest(content("new-results.md"), content("new-results.json")),
  "/how-known/": () => newest(content("how-known.md"), content("how-known.json"), all),
  "/k-kq-kw/": () => all,
  "/progress/": () => newest(content("progress.md"), all),
  "/real-forms/": () => code("real-forms"),
  "/first-unknown-stable-stem/": () => [atlasDate("classical_stable"), code("first-unknown")],
  "/orders-of-stable-stems/": () => [atlasDate("classical_stable"), code("stem-orders")],
  "/groups-of-homotopy-spheres/": () => [
    atlasDate("classical_stable"),
    ext("stem-ranges-lwx-2.json"),
    code("homotopy-spheres"),
  ],
  "/lean/": () => fileDate("lean/"),
  "/lean/statements/": () => fileDate("lean/"),
  "/lean/statements/maps/": () => fileDate("lean/AtlasOfSpheres/Maps.lean"),
  "/lean/definitions/": () => fileDate("lean/"),
  "/lean/elsewhere/": () => newest(B.efforts.map((e) => e.checked?.on)),
  "/tools/": () => code("tools"),
  "/tools/speed/": () => [code("tools"), ext("cmot-timing.json", "algnov-timing.json")],
  "/tools/others/": () => code("tools"),
  "/ext/": () => [code("ext"), ext("names-c-2.json")],
  "/ext/classical/": () => ext("names-c-2.json", "low-stems-2.json"),
  "/ext/motivic-c/": () => ext("names-c-2.json", "motivic-c-adams-2.json"),
  "/ext/large/": () => ext("large-2.json", "stem-bounds-2.json", "stem-ranges-lwx-2.json"),
  "/ext/motivic-r/": () =>
    ext("motivic-r-2.json", "motivic-r-adams-2.json", "motivic-r-adams-long-2.json", "motivic-r-belmont-isaksen.json"),
  "/ext/motivic-r/classes/": () => ext("motivic-r-generators-2.json"),
  "/ext/c2/": () => ext("c2-2.json", "c2-adams-2.json"),
  "/ext/c2/tables/": () => ext("c2-guillou-isaksen.json"),
  "/ext/explainer/": () => code("explainer"),
  "/ext/odd/": () => [3, 5, 7, 11, 13, 17, 19, 23].map((p) => ext(`adams-novikov-${p}.json`)),
};
const PATTERNS = [
  [/^\/ext\/odd\/(\d+)\/$/, (p) => ext(`adams-novikov-${p}.json`)],
  [/^\/ext\/mod-tau\/(?:higher\/)?$/, () => ext("mod-tau-2.json")],
  [/^\/ext\/mod-tau\/(\w+)\//, (x) => ext(`mod-tau-cofibre-${x}.json`)],
  [/^\/(?:open|lean\/statements)\/([\w-]+)\//, (path) => byPath[path] && atlasDate(byPath[path])],
  [/^\/(about|conventions|data|news|impressum|privacy)\/$/, (slug) => content(`${slug}.md`)],
];
/** The date of a page that does not give one itself; null where nothing says when it changed. */
export function pageDate(path) {
  if (DATES[path]) return newest(DATES[path]());
  for (const [re, of] of PATTERNS) {
    const m = re.exec(path);
    if (m) return newest(of(...m.slice(1)));
  }
  return null;
}
