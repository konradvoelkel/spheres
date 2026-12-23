// Writes the drawings beside the headings of the areas (web/lib/backdrops.mjs, SPEC §13.51) to assets/areas/. They are drawn at
// every build, since two of them are made from the data: the shelf of the sources and the Ext chart.
import { DRAWINGS, extDrawing, refsDrawing } from "../lib/backdrops.mjs";
import { B } from "./bundle.mjs";
import { CSV } from "./ext.mjs";
import { BACKDROPS } from "./frame.mjs";
import { writeLater } from "./output.mjs";
import { refUses } from "./pages/refs.mjs";

const extRows = CSV.trim()
  .split("\n")
  .slice(1)
  .map((line) => line.split(","));
const draw = {
  ...DRAWINGS,
  ext: () => extDrawing(extRows),
  refs: () => refsDrawing(B.references.map((r) => ({ id: r.id, year: r.year, uses: refUses(r) }))),
};
for (const area of Object.values(BACKDROPS)) writeLater.push([`assets/areas/${area}.svg`, draw[area]()]);
