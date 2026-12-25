import { test } from "node:test";
import assert from "node:assert/strict";
import { authorList, citedIds, citeVars, numbering, workLine } from "../lib/essay-cite.mjs";

const records = {
  Hopf1931: {
    id: "Hopf1931",
    authors: ["Heinz Hopf"],
    year: 1931,
    title: "Über $S^3$",
    venue: "Math. Ann.",
    volume: "104",
    pages: "637–665",
  },
  Adams1960: { id: "Adams1960", authors: ["J. F. Adams"], year: 1960, title: "On the non-existence" },
  Adams1958: { id: "Adams1958", authors: ["J. F. Adams"], year: 1958, title: "On the nonexistence" },
};
const md = "Hopf [@Hopf1931, p. 637] and Adams [@Adams1960; @Adams1958, §1]; again [@Hopf1931]. A link [x](/y/) stays.";

test("the cited works are numbered by author and year", () => {
  assert.deepEqual(citedIds(md), ["Hopf1931", "Adams1960", "Adams1958"]);
  assert.deepEqual(
    [...numbering(md, records)],
    [
      ["Adams1958", 1],
      ["Adams1960", 2],
      ["Hopf1931", 3],
    ],
  );
  assert.throws(
    () => numbering("[@Nobody2000]", records, "essay x"),
    /essay x: cited but not in a bibliography: Nobody2000/,
  );
});

test("a citation becomes numbers with locators, linked to the list", () => {
  const { text, vars } = citeVars(md, numbering(md, records));
  assert.equal(text, "Hopf {{cite0}} and Adams {{cite1}}; again {{cite2}}. A link [x](/y/) stays.");
  assert.equal(vars.cite0.html, '<span class="cite">[<a href="#ref-Hopf1931">3</a>, p. 637]</span>');
  assert.equal(
    vars.cite1.html,
    '<span class="cite">[<a href="#ref-Adams1960">2</a>; <a href="#ref-Adams1958">1</a>, §1]</span>',
  );
});

test("a line of the list", () => {
  assert.equal(authorList(["A", "B", "C"]), "A, B and C");
  assert.match(
    workLine(records.Hopf1931),
    /^Heinz Hopf\. <cite>Über .*<\/cite>\. Math\. Ann\. 104 \(1931\), 637–665\.$/,
  );
  assert.equal(workLine(records.Adams1960), "J. F. Adams. <cite>On the non-existence</cite>. (1960).");
});
