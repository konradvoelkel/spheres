// The works the atlas uses, for /notes/history/ and its table /notes/history/works/ (web/lib/works.mjs counts the citations).
import { readdirSync, readFileSync } from "node:fs";
import { join } from "node:path";
import { citedIds } from "../lib/essay-cite.mjs";
import { logOfChecks } from "../lib/log-of-checks.mjs";
import { worksUsed } from "../lib/works.mjs";
import { ROOT } from "./config.mjs";
import { B } from "./bundle.mjs";

const dir = join(ROOT, "web/content/essays");
const HISTORY = "history.md";
// the history itself is left out: it would make every work it tells of a used one
const essays = Object.fromEntries(
  readdirSync(dir)
    .filter((f) => f.endsWith(".md") && f !== HISTORY)
    .map((f) => [f.slice(0, -3), readFileSync(join(dir, f), "utf8")]),
);
const history = readFileSync(join(dir, HISTORY), "utf8");
const told = new Set([...citedIds(history), ...[...history.matchAll(/\/refs\/([A-Za-z0-9]+)\//g)].map(([, id]) => id)]);
const rows = worksUsed({ bundle: B, essays, log: logOfChecks(ROOT) })
  .filter((r) => !r.letter)
  .map((r) => ({ ...r, told: told.has(r.id) }));

/** From the oldest to the newest; personal letters are not listed. */
export const WORKS = rows.filter((r) => Object.keys(r.uses).length);
/** In the bibliography, but cited by nothing. */
export const UNUSED = rows.filter((r) => !Object.keys(r.uses).length);
