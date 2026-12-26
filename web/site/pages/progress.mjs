// /progress/: how much of its goal each atlas fills, and the Lean proofs over time.
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { blocks } from "../../lib/md.mjs";
import { ROOT } from "../config.mjs";
import { foldAll, page } from "../frame.mjs";
import { goalsTable, leanGraph, numbersTable, progressLegend, progressOf, RECORDS } from "../progress.mjs";

page("/progress/", {
  sided: true,
  title: "Progress",
  description:
    "How far the Atlas of Spheres is: per atlas a goal, how many of its groups are wholly known, how far without a " +
    "gap, and how many are proved in Lean.",
  body: blocks(readFileSync(join(ROOT, "web/content/progress.md"), "utf8"), "progress", {
    bars: {
      html:
        progressLegend() +
        '<h2 class="sr-only">Atlas by atlas</h2>' + // the level between the page's heading and the atlases'
        foldAll +
        RECORDS.map((r) => progressOf(r.atlas, { open: r.atlas === "classical_unstable" })).join(""),
    },
    lean_groups: RECORDS.reduce((s, r) => s + (r.counts.L ?? 0), 0),
    lean_graph: { html: leanGraph() },
    numbers: { html: numbersTable() },
    goals: { html: goalsTable() },
  }),
  module: "progress.js",
});
