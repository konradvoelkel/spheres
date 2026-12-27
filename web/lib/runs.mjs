// A long list of numbers in short: 5, 6, 7, …, 93 as one run, with the step where it is not 1.

/** The items of `xs` (sorted by `num`) as runs of at least `least` with equal steps and the same `same`; shorter ones are cut into
 *  single items: [[first, last, step, how many], …]. */
export function runs(xs, num, same = () => "", least = 4) {
  const out = [];
  for (let i = 0; i < xs.length; ) {
    const step = i + 1 < xs.length ? num(xs[i + 1]) - num(xs[i]) : 0;
    let j = i;
    while (j + 1 < xs.length && num(xs[j + 1]) - num(xs[j]) === step && same(xs[j + 1]) === same(xs[i])) j++;
    if (step > 0 && j - i + 1 >= least) {
      out.push([xs[i], xs[j], step, j - i + 1]);
      i = j + 1;
    } else {
      out.push([xs[i], xs[i], 0, 1]);
      i++;
    }
  }
  return out;
}
