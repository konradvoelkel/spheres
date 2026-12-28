// The table of the works the atlas uses, as tab-separated text, from the oldest to the newest (web/lib/works.mjs):
//   node web/works.mjs [--bundle build/atlas-bundle.json] [--summary]
// --summary prints counts only: works per decade, how they were read, the works that nothing cites.
import { citedIds } from "./lib/essay-cite.mjs";
import { readdirSync, readFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";
import { logOfChecks } from "./lib/log-of-checks.mjs";
import { usesText, worksUsed } from "./lib/works.mjs";

const ROOT = join(dirname(fileURLToPath(import.meta.url)), "..");
const at = process.argv.indexOf("--bundle");
const bundle = JSON.parse(readFileSync(at > 0 ? process.argv[at + 1] : join(ROOT, "build/atlas-bundle.json"), "utf8"));
const dir = join(ROOT, "web/content/essays");
const essays = Object.fromEntries(
  readdirSync(dir)
    .filter((f) => f.endsWith(".md"))
    .map((f) => [f.replace(/\.md$/, ""), readFileSync(join(dir, f), "utf8")]),
);
const rows = worksUsed({ bundle, essays, log: logOfChecks(ROOT) });

if (process.argv.includes("--summary")) {
  const count = (key) => {
    const n = {};
    for (const r of rows) n[key(r)] = (n[key(r)] || 0) + 1;
    return Object.entries(n)
      .map(([k, v]) => `${k}: ${v}`)
      .join(", ");
  };
  const names = (keep) =>
    rows
      .filter(keep)
      .map((r) => r.id)
      .join(", ") || "none";
  console.log(`${rows.length} works, ${rows[0].year} to ${rows.at(-1).year}`);
  console.log(`per decade: ${count((r) => `${Math.floor(r.year / 10)}0s`)}`);
  console.log(`reading: ${count((r) => r.reading)}`);
  console.log(`letters: ${names((r) => r.letter)}`);
  console.log(`not read: ${names((r) => r.reading === "not read" || r.reading === "no copy")}`);
  console.log(`cited at second hand: ${names((r) => r.secondHand)}`);
  console.log(`marked as an original source: ${rows.filter((r) => r.original).length}`);
  console.log(`cited by nothing: ${names((r) => !Object.keys(r.uses).length)}`);
  console.log(`not in the log of checks: ${names((r) => !r.logged)}`);
  const told = new Set(citedIds(essays.history || ""));
  console.log(`not in the history: ${names((r) => !r.letter && !told.has(r.id))}`);
} else {
  const line = (cells) => console.log(cells.join("\t"));
  line([
    "id",
    "year",
    "authors",
    "title",
    "venue",
    "used for",
    "marked original",
    "second hand",
    "reading",
    "in the log",
  ]);
  for (const r of rows)
    line([
      r.id,
      r.year,
      r.authors.join(", "),
      r.title,
      r.venue,
      usesText(r),
      r.original,
      r.secondHand,
      r.reading,
      r.logged ? "yes" : "no",
    ]);
}
