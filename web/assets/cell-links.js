// The links of a cell along the maps to other atlases, as the drawer shows them.
import { el, esc, groupBy, typeset } from "./dom.js";
import { mergePrimes } from "./grid-core.js";
import { hypWords, valueMark } from "./words.js";

/** A link's URL, over the base shown here when the map starts from it and the other atlas has it (stabilization
 *  over ℂ opens the stable atlas over ℂ); otherwise as built (the base the link is evaluated at). */
export function linkUrl({ D, st }, l) {
  const { bases, defaultBase } = D.atlases[l.to] ?? {};
  const startsHere = l.ab === st.base || (l.abs || []).includes(st.base);
  if (l.dir !== "out" || !bases?.includes(st.base) || !startsHere) return l.url;
  const u = new URL(l.url, location.origin);
  if (st.base === defaultBase) u.searchParams.delete("base");
  else u.searchParams.set("base", st.base);
  return u.pathname + u.search + u.hash;
}

/** "In other atlases", and the maps within the atlas (into the stable group) under a heading of their own. */
export function linkSections(view, c) {
  const inside = (l) => l.to === view.D.atlas;
  return [
    ["In other atlases", c.links.filter((l) => !inside(l))],
    ["In this atlas", c.links.filter(inside)],
  ]
    .filter(([, links]) => links.length)
    .map(([heading, links]) => linksBlock(view, { ...c, links }, heading));
}

/** One group per atlas. At most three links per atlas show at once, isomorphisms first; the rest, and
 *  every link about whose map nothing is recorded, wait behind "+N more". */
function linksBlock(view, c, heading) {
  const box = el("section", "links", el("h3", null, heading));
  for (const [atlas, links] of groupBy(c.links, (l) => l.atlas)) {
    const sign = view.console?.querySelector(`a[data-atlas="${links[0].to}"] .sg`);
    box.append(el("h4", null, sign?.cloneNode(true), atlas));
    const notIso = (l) => (l.props.some(([what]) => what === "an isomorphism") ? 0 : 1);
    const known = links.filter((l) => l.props.length).sort((x, y) => notIso(x) - notIso(y));
    const bare = links.filter((l) => !l.props.length);
    const shown = known.slice(0, 3);
    const rest = [...known.slice(3), ...bare];
    if (shown.length) box.append(linkList(view, c, shown));
    if (rest.length)
      box.append(
        el(
          "details",
          "more",
          el("summary", null, moreWords(shown.length, rest.length, bare.length)),
          linkList(view, c, rest),
        ),
      );
  }
  return box;
}

function moreWords(shown, rest, bare) {
  if (!shown) return `${rest} link${rest === 1 ? "" : "s"}: nothing recorded about the map`;
  if (!bare) return `+${rest} more`;
  return `+${rest} more (${bare === rest ? "nothing" : `${bare} with nothing`} recorded about the map)`;
}

/** Links under one heading per map ("← Geometric fixed points (over C₂)"), one short line per cell. */
function linkList(view, c, links) {
  const heading = (l) => `${l.dir === "out" ? "→" : "←"} ${l.label}${l.base ? ` (over ${l.base})` : ""}`;
  const lists = [...groupBy(links, heading)].map(([text, ls]) =>
    el("li", null, text, el("ul", null, ...ls.map((l) => linkItem(view, c, l)))),
  );
  return el("ul", "links", ...lists);
}

function linkItem(view, c, l) {
  const { D } = view;
  const a = typeset("a", null, D.html[l.g]);
  a.href = `${linkUrl(view, l)}&from=${D.atlas}:${c.id}`; // the console there can switch back to this cell
  const li = el("li", null, a);
  if (l.val !== null) {
    // a localized value is not the group: "⊗ℚ: K…", "∧₂: ℤ/8" (UX review 2026-12-06)
    const value = typeset("span", null, (l.vl ? ` ${esc(valueMark(l.vl))}: ` : " = ") + D.html[l.val]);
    if (l.vl) value.title = l.vl.w;
    li.append(value);
    if (l.rq) {
      const dagger = el("sup", null, "†");
      dagger.title = `only with: ${hypWords(D, l)}`;
      li.append(dagger);
    }
  }
  if (l.props.length) {
    const main = l.props.length - (l.more ?? 0);
    li.append(el("span", "legend", " — ", ...propsWords(D, l.props.slice(0, main))));
    if (l.more)
      li.append(
        " ",
        el(
          "details",
          "more-sources",
          el("summary", null, `${l.more} more statement${l.more === 1 ? "" : "s"}`),
          el("span", "legend", ...propsWords(D, l.props.slice(main))),
        ),
      );
  }
  return li;
}

/** What is recorded of the map on this cell, each statement with the work that proves it, linked to the item: "an isomorphism
 *  (Heller–Ormsby 2018)". Rules that differ only in the completion prime share one clause: "an isomorphism (after
 *  p-completion), for p = 2, 3, 5, 7". */
function propsWords(D, props) {
  const itemLink = (by, text) => {
    const it = D.items[by];
    if (!it?.url) return text ?? it?.title ?? by;
    return el("a", { href: it.url, title: `${it.title} (${by})` }, text ?? it.ref ?? it.title);
  };
  return mergePrimes(props, (by) => D.items[by]?.title).flatMap((e, i) => [
    i ? "; " : "",
    e.what,
    ...(e.primes
      ? [", for p = ", ...e.primes.flatMap(([p, by], j) => [j ? ", " : "", itemLink(by, String(p))])]
      : [" (", itemLink(e.by), ")"]),
  ]);
}
