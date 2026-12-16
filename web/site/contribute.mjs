// Contributions and expert votes (SPEC §14): the links and the buttons.
import { esc } from "../lib/md.mjs";
import { WRITE } from "./config.mjs";

// The buttons are filled in by app.js from /api/votes; without JavaScript only the link remains.
export function contribUrl({ atlas, target, source, base, item }) {
  const q = new URLSearchParams();
  const idx = (o) =>
    Object.entries(o)
      .map(([k, x]) => `${k}=${x}`)
      .join(",");
  if (atlas) q.set("atlas", atlas);
  if (target && Object.keys(target).length) q.set("target", idx(target));
  if (source && Object.keys(source).length) q.set("source", idx(source));
  if (base) q.set("base", base);
  if (item) q.set("item", item);
  return `/contribute/?${q.toString()}`;
}
export const votes = (key) => (WRITE ? `<span class="votes" data-vote-key="${esc(key)}"></span>` : "");
export const actions = (it, cell = true) =>
  !WRITE
    ? ""
    : `<p class="actions"><a class="button" href="${esc(
        contribUrl({
          atlas: it.atlas,
          target: cell ? it.target : null,
          source: cell ? it.source : null,
          base: it.base?.id,
          item: it.id,
        }),
      )}">Add information</a> ${votes(it.id)}</p>`;
