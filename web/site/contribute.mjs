// Contributions (SPEC §14): "Add information" and "Report a mistake", two links to the same form.
import { esc } from "../lib/md.mjs";
import { WRITE } from "./config.mjs";

export function contribUrl({ atlas, target, source, base, item, about }) {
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
  if (about) q.set("about", about);
  return `/contribute/?${q.toString()}`;
}
/** The two links for a result; `about` is what contribUrl takes. */
export const contribLinks = (about) =>
  WRITE
    ? `<p class="actions"><a class="button" href="${esc(contribUrl(about))}">Add information</a> ` +
      `<a href="${esc(contribUrl({ ...about, about: "mistake" }))}">Report a mistake</a></p>`
    : "";
export const actions = (it, cell = true) =>
  contribLinks({
    atlas: it.atlas,
    target: cell ? it.target : null,
    source: cell ? it.source : null,
    base: it.base?.id,
    item: it.id,
  });
