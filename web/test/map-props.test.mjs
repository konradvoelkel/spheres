import assert from "node:assert/strict";
import { test } from "node:test";
import { strongest } from "../lib/map-props.mjs";

const after = (p) => p.after ?? "";
const P = (by, property, more = {}) => ({ by, property, status: "proved", ...more });
const ids = ({ main, more }) => [main.map((p) => p.by), more.map((p) => p.by)];

test("an isomorphism makes onto, one-to-one and its own completions superfluous", () => {
  const props = [P("s", "surjective"), P("c2", "iso", { after: "after 2-completion" }), P("i", "iso"), P("j", "iso")];
  assert.deepEqual(ids(strongest(props, after)), [["i"], ["s", "c2", "j"]]);
});

test("a completed isomorphism does not hide an integral statement or another prime", () => {
  const props = [
    P("s", "surjective"),
    P("c2", "iso", { after: "after 2-completion" }),
    P("c3", "iso", { after: "after 3-completion" }),
  ];
  assert.deepEqual(ids(strongest(props, after)), [["s", "c2", "c3"], []]);
});

test("one-to-one and onto stay side by side; an announced isomorphism hides nothing", () => {
  assert.deepEqual(ids(strongest([P("a", "injective"), P("b", "surjective")], after)), [["a", "b"], []]);
  const announced = [P("x", "iso", { status: "announced" }), P("b", "surjective")];
  assert.deepEqual(ids(strongest(announced, after)), [["x", "b"], []]);
});
