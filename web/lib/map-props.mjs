// What is recorded of a map on one cell, the strongest statement first.
const IMPLIES = {
  iso: ["iso", "split_surjective", "surjective", "injective"],
  split_surjective: ["split_surjective", "surjective"],
};

/** Whether the statement q makes p superfluous: q is proved, says at least as much, and holds without a condition or under
 *  the same one (after). An announced statement stands behind a proved one, never the other way round. */
const covers = (q, p, after) =>
  q.status === "proved" &&
  (IMPLIES[q.property] ?? [q.property]).includes(p.property) &&
  (!after(q) || after(q) === after(p));

/** The statements about a map in two lists: `main`, which no other one makes superfluous, and `more`, the rest (weaker
 *  statements and further sources of the same one). after(p): the condition p holds under, "" for none. */
export function strongest(props, after) {
  const main = [];
  const more = [];
  props.forEach((p, i) => {
    const beaten = props.some((q, j) => j !== i && covers(q, p, after) && (!covers(p, q, after) || j < i));
    (beaten ? more : main).push(p);
  });
  return { main, more };
}
