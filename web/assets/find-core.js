// "Go to a group": reads a homotopy group as people type it and names its place in the atlas. No page here, so that the
// tests run without a browser; find.js holds the form.

const GROUPS = { su: ["su", "SU"], so: ["so", "SO"], sp: ["sp", "Sp"] };
const EXCEPTIONAL = { g2: 2, f4: 4, e6: 6, e7: 7, e8: 8 };
const HELP = "Write a group like pi_23(S^9), 20-stem, pi_7(SU(3)) or pi_{3,2}(S^{2,1}).";

/** One spelling for all: π₂₃(S⁹), $\pi_{23}(S^9)$ and "pi_23 S^9" become pi23s9. */
const plain = (text) =>
  text
    .normalize("NFKC")
    .toLowerCase()
    .replace(/π|\\pi(?![a-z])/g, "pi")
    .replace(/[−–‐‑]/g, "-")
    .replace(/\\[a-z]+/g, "")
    .replace(/[\s$_^{}()\\]/g, "");

const N = "-?\\d+(?:[+-]\\d+)*";
const number = (s) => s.match(/[+-]?\d+/g).reduce((sum, x) => sum + Number(x), 0);
const inRange = (x, [first, last]) => x >= first && x <= last;

/**
 * The place of a group. `atlas` says what there is: {stems, unstable: {k, n}, su, so, sp, exceptional: {i, n},
 * spheres: {motivic, c2}}, ranges as [first, last] and spheres as the names of their pages.
 * @returns {{url: string} | {say: string}} an address, or a sentence on why there is none
 */
export function findGroup(text, atlas) {
  const t = plain(text);
  const stem = t.match(/^(?:the)?(?:stable)?(?:(\d+)(?:-?(?:st|nd|rd|th))?-?(?:stable)?stem|stem-?(\d+))$/);
  const stable = t.match(new RegExp(`^pi(?:s(${N})|(${N})s?)$`));
  if (stem || stable) return stemPlace(number((stem ?? stable).slice(1).find(Boolean)), atlas);

  const sphere = t.match(new RegExp(`^pi(${N})s(\\d+)$`));
  if (sphere) return spherePlace(number(sphere[1]), Number(sphere[2]), atlas);

  const group = t.match(new RegExp(`^pi(${N})(su|so|sp)(\\d+)$`));
  if (group) {
    const [path, name] = GROUPS[group[2]];
    return groupPlace(path, `${name}(${group[3]})`, number(group[1]), Number(group[3]), atlas[path]);
  }
  const exceptional = t.match(new RegExp(`^pi(${N})(g2|f4|e6|e7|e8)$`));
  if (exceptional) {
    const [, i, name] = exceptional;
    return groupPlace("exceptional", name.toUpperCase(), number(i), EXCEPTIONAL[name], atlas.exceptional);
  }

  // two degrees: motivic, or C₂-equivariant where C_2 is written; without a sphere, or with a bare S, the stable group
  const two = t.match(new RegExp(`^pi(c2)?(${N}),(${N}?)(c2)?(?:s(?:(\\d+),(\\d+))?)?$`));
  if (two?.[3]) {
    const theory = two[1] || two[4] ? "c2" : "motivic";
    const [s, w] = [number(two[2]), number(two[3])];
    if (two[5] === undefined) return { url: `/${theory}-stable/#cell=_.${s}.${w}` };
    const [p, q] = [Number(two[5]), Number(two[6])];
    if (!atlas.spheres[theory].includes(`${p}-${q}`))
      return { say: `The ${theory === "c2" ? "C₂-equivariant" : "motivic"} atlas has no page for S^{${p},${q}}.` };
    return { url: `/${theory}-unstable/s/${p}-${q}/#cell=${p}.${q}_${s}.${w}` };
  }
  return { say: HELP };
}

function stemPlace(k, { stems }) {
  if (k < 0) return { say: `Stem ${k} is 0: there are no stable groups in negative degrees.` };
  if (!inRange(k, stems)) return { say: `The atlas has the stable stems up to ${stems[1]}.` };
  return { url: `/classical-stable/stem/${k}/` };
}

function spherePlace(i, n, atlas) {
  const k = i - n;
  if (i < 1 || n < 1) return { say: "The table begins with π₁ and the circle S¹." };
  if (k < 0) return { say: `π_${i}(S^${n}) = 0, since ${i} is smaller than ${n}.` };
  if (inRange(k, atlas.unstable.k) && inRange(n, atlas.unstable.n))
    return { url: `/classical-unstable/#cell=${n}_${i}` };
  // from n = k + 2 on it is the stable stem
  if (n >= k + 2 && inRange(k, atlas.stems)) return { url: `/classical-stable/stem/${k}/` };
  return { say: `π_${i}(S^${n}) lies outside the table, which goes to stem ${atlas.unstable.k[1]}.` };
}

function groupPlace(path, name, i, n, range) {
  if (inRange(i, range.i) && (path === "exceptional" || inRange(n, range.n)))
    return { url: `/classical-${path}/#cell=${n}_${i}` };
  const sizes = path === "exceptional" ? "" : ` and n from ${range.n[0]} to ${range.n[1]}`;
  return { say: `π_${i}(${name}) lies outside the table, which has π_${range.i[0]} to π_${range.i[1]}${sizes}.` };
}
