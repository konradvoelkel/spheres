// The items, for counters and for the drawer's templates.
import { inline } from "../lib/md.mjs";
import { entries, families, LEAN_BY, LEAN_PAGE, mapRules, refs, rules, sequences, tables } from "./bundle.mjs";
import { itemUrl, kindOf, leanPageUrl, shortRef, titleHtml, titlePlain } from "./links.mjs";
import { byModel, itemBadge, leanBadge, leanProved, verifBadge } from "./badges.mjs";
import { citeList, SRC_SKIP } from "./sources.mjs";

export const allItems = {};
for (const [kind, coll] of [
  ["entry", entries],
  ["family", families],
  ["rule", rules],
  ["table", tables],
]) {
  for (const it of Object.values(coll)) {
    allItems[it.id] = {
      kind,
      title: titlePlain(it),
      url: itemUrl(it.id),
      tp: (it.techniques || []).filter((t) => t.role === "primary").map((t) => t.id),
      tc: (it.techniques || []).filter((t) => t.role !== "primary").map((t) => t.id),
    };
  }
}
for (const r of Object.values(mapRules))
  allItems[r.id] = { kind: "map rule", title: titlePlain(r), url: itemUrl(r.id), tp: [], tc: [] };
for (const q of Object.values(sequences))
  allItems[q.id] = { kind: "exact sequence", title: titlePlain(q), url: itemUrl(q.id), tp: [], tc: [] };
// The drawer links a value to its item's Lean section (M10): ln is the number of Lean statements of the item.
// lu: the page with the statements where it is not the item's own (a table's Lean page), for the drawer's links to them.
for (const [id, it] of Object.entries(allItems)) {
  const n = (LEAN_BY.statements[id] || []).length;
  if (n) it.ln = n;
  if (leanProved(id)) it.lp = 1;
  if (LEAN_PAGE.has(id)) it.lu = leanPageUrl(id);
}
// ref: the work an item rests on first ("Heller–Ormsby 2018"), the name of a statement about a map in the drawer
export function mainRef(it) {
  const cits = (it.citations || []).filter((c) => refs[c.ref]);
  const c = cits.find((x) => !SRC_SKIP.has(x.role)) || cits[0];
  return c ? shortRef(refs[c.ref]) : null;
}
for (const coll of [entries, families, rules, tables, mapRules, sequences])
  for (const it of Object.values(coll)) {
    const ref = mainRef(it);
    if (ref) allItems[it.id].ref = ref;
  }
// vb: the item's level was set by Claude (the drawer's Verification row says so)
for (const coll of [entries, families, rules, tables, mapRules, sequences])
  for (const it of Object.values(coll)) if (byModel(it.verification)) allItems[it.id].vb = 1;

export function itemTemplate(id) {
  const [kind, it] = kindOf(id);
  if (!it) return "";
  return (
    `<template id="item-${id}"><h3>${titleHtml(it)} ${itemBadge(it)} ${verifBadge(it.verification)}${leanBadge(id)}` +
    "</h3>" +
    `<div>${inline(it.statement, `${kind} ${id}`)}</div><h4>Citations</h4>${citeList(it.citations, id)}</template>`
  );
}
