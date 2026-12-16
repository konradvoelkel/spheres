// The site's one style sheet, /assets/style.css, from its parts in web/assets/style/. Their numbers are their order, and the
// order matters: a later rule wins over an earlier one of the same weight.
import { readdirSync, readFileSync } from "node:fs";

const PARTS = new URL("../assets/style/", import.meta.url);

export const styleSheet = () =>
  readdirSync(PARTS)
    .sort()
    .map((part) => readFileSync(new URL(part, PARTS), "utf8"))
    .join("\n");
