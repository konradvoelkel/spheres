// "Go to a group": the spellings people type, and where they lead.
import assert from "node:assert/strict";
import { test } from "node:test";
import { findGroup } from "../assets/find-core.js";

const ATLAS = {
  stems: [0, 127],
  unstable: { k: [-1, 89], n: [1, 90] },
  su: { i: [1, 36], n: [2, 13] },
  so: { i: [1, 36], n: [2, 38] },
  sp: { i: [1, 36], n: [1, 7] },
  exceptional: { i: [1, 81] },
  spheres: { motivic: ["2-1", "3-2"], c2: ["2-1"] },
};
const leads = (url, ...spellings) => {
  for (const s of spellings) assert.deepEqual(findGroup(s, ATLAS), { url }, s);
};
const says = (pattern, ...spellings) => {
  for (const s of spellings) assert.match(findGroup(s, ATLAS).say ?? "an address", pattern, s);
};

test("a group of a sphere", () => {
  leads("/classical-unstable/#cell=9_23", "pi_23(S^9)", "π₂₃(S⁹)", "$\\pi_{23}(S^9)$", "pi_{9+14}(S^{9})", "pi23 S9");
  leads("/classical-unstable/#cell=2_3", "\\pi_3\\left(S^2\\right)", "Pi_3(s^2)", "\\pi_{3}(\\mathbb{S}^{2})");
});

test("a stable stem", () => {
  leads(
    "/classical-stable/stem/20/",
    "20-stem",
    "stem 20",
    "the 20th stable stem",
    "pi_20^s",
    "π₂₀ˢ",
    "\\pi^s_{20}",
    "pi_20(S)",
  );
  leads("/classical-stable/stem/0/", "pi_0^s", "0-stem");
  leads("/classical-stable/stem/100/", "pi_300(S^200)"); // the table ends before it, the group is stable
});

test("groups that act on spheres", () => {
  leads("/classical-su/#cell=3_7", "pi_7(SU(3))", "π₇(SU(3))", "\\pi_7(\\operatorname{SU}(3))");
  leads("/classical-sp/#cell=2_10", "pi_10(Sp(2))");
  leads("/classical-exceptional/#cell=2_6", "pi_6(G_2)");
});

test("two degrees: motivic, and equivariant with C_2", () => {
  leads("/motivic-unstable/s/2-1/#cell=2.1_3.2", "pi_{3,2}(S^{2,1})", "π_{3,2} S^{2,1}");
  leads("/motivic-stable/#cell=_.3.-1", "pi_{3,-1}", "pi_{3,−1}(S)");
  leads("/c2-unstable/s/2-1/#cell=2.1_23.2", "pi^{C_2}_{23,2}(S^{2,1})", "pi_{23,2}^{C_2}(S^{2,1})");
  leads("/c2-stable/#cell=_.3.2", "pi^{C_2}_{3,2}");
});

test("what has no place gets a sentence", () => {
  says(/= 0, since 3 is smaller than 5/, "pi_3(S^5)");
  says(/up to 127/, "pi_200^s");
  says(/outside the table/, "pi_200(S^3)", "pi_50(SU(3))", "pi_7(SU(40))", "pi_100(E_8)");
  says(/no page for S\^\{9,1\}/, "pi_{3,2}(S^{9,1})");
  says(/^Write a group/, "", "hello", "pi", "pi_n(S^2)", "pi_1(SL_2)", "pi_3(S^)x", "<b>", "pi_{3,}");
});
