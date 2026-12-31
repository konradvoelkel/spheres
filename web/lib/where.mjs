/**
 * A condition of a family for reading: four or more alternatives `x == a or x == b or …` for the same x become
 * `x in {a, b, …}`. Only where the run stands alone between brackets, ends or `or`, so that an `and` beside it keeps
 * its meaning. For display only; the data keep the condition in full.
 */
export function shortWhere(where) {
  return where.replace(
    /(?<=^|\(| or )([a-z]\w*(?: % \d+)?) == -?\d+(?: or \1 == -?\d+){3,}(?=$|\)| or )/g,
    (run, x) =>
      `${x} in {${run
        .split(" or ")
        .map((t) => t.slice(x.length + 4))
        .join(", ")}}`,
  );
}
