// Formulas for scripts/argument_page.py: reads a JSON list [{tex, display}] on standard input and writes the list of
// their renderings by KaTeX, as the site renders them (HTML with MathML for screen readers; the page brings KaTeX's
// stylesheet and fonts with it). The macros are those of the site (web/katex-macros.json).
import { readFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";
import katex from "katex";

const ROOT = join(dirname(fileURLToPath(import.meta.url)), "..");
const macros = JSON.parse(readFileSync(join(ROOT, "web/katex-macros.json"), "utf8"));
const jobs = JSON.parse(readFileSync(0, "utf8"));
process.stdout.write(
  JSON.stringify(
    jobs.map(({ tex, display }) =>
      katex.renderToString(tex, {
        displayMode: Boolean(display),
        throwOnError: false,
        macros: { ...macros },
      }),
    ),
  ),
);
