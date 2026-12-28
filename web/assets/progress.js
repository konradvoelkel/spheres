// The pictures of /progress/ and the home page: what stands under the pointer. They are drawn at build time; the data file is fetched
// when a picture is first pointed at, and without it they only say nothing.
import { setHtml } from "./html.js";
import { says } from "./progress-core.js";

const tip = document.createElement("div");
tip.id = "pg-tip";
tip.hidden = true;
document.body.append(tip);
let records = null;
const load = () =>
  (records ??= fetch("/data/progress.json")
    .then((r) => (r.ok ? r.json() : { list: [] }))
    .then((d) => new Map(d.list.map((rec) => [rec.atlas, rec])))
    .catch(() => new Map()));

const hide = () => {
  tip.hidden = true;
  over = null;
};
let over = null;
async function show(svg, ev) {
  over = svg;
  const rec = (await load()).get(svg.dataset.atlas);
  if (!rec || over !== svg) return;
  const box = svg.getBoundingClientRect();
  const html = says(rec, svg.dataset.view, (ev.clientX - box.left) / box.width, (ev.clientY - box.top) / box.height);
  tip.hidden = !html;
  if (!html) return;
  setHtml(tip, html);
  const { offsetWidth: w, offsetHeight: h } = tip;
  tip.style.left = `${Math.max(6, Math.min(document.documentElement.clientWidth - w - 6, ev.clientX + 12))}px`;
  tip.style.top = `${ev.clientY - h - 12 < 4 ? ev.clientY + 16 : ev.clientY - h - 12}px`;
}
for (const svg of document.querySelectorAll("svg[data-view]")) {
  svg.addEventListener("pointermove", (ev) => show(svg, ev));
  svg.addEventListener("pointerdown", (ev) => show(svg, ev));
  svg.addEventListener("pointerleave", hide);
}
addEventListener("scroll", hide, { passive: true });
