// A closed braid as a drawing, from its word: i for σ_i, −i for its inverse. In σ_i the strand that comes from place i goes over.

/** @returns {{svg: string, W: number, H: number, strands: number[]}} strands: the place at which each strand ends */
export const closedBraid = (n, word, label) => {
  const DX = 62;
  const DY = 34;
  const LEFT = 26 + n * 14;
  const TOP = 18 + n * 14;
  const at = Array.from({ length: n }, (_, i) => i); // at[place] = strand
  const X = (k) => LEFT + k * DX;
  const Y = (place) => TOP + 26 + place * DY;
  const out = [];
  const line = (s, d) => `<path class="s${s}" d="${d}"/>`;
  const gap = (d) => `<path class="gap" d="${d}"/>`;
  word.forEach((letter, k) => {
    const i = Math.abs(letter) - 1;
    const step = (from, to) =>
      `M${X(k)} ${Y(from)}C${X(k) + DX / 2} ${Y(from)} ${X(k) + DX / 2} ${Y(to)} ${X(k + 1)} ${Y(to)}`;
    at.forEach((s, place) => {
      if (place !== i && place !== i + 1) out.push(line(s, step(place, place)));
    });
    const down = [at[i], step(i, i + 1)];
    const up = [at[i + 1], step(i + 1, i)];
    const [over, under] = letter > 0 ? [down, up] : [up, down];
    out.push(line(...under), gap(over[1]), line(...over));
    [at[i], at[i + 1]] = [at[i + 1], at[i]];
  });
  const R = X(word.length);
  // the closing arcs go round above the braid, the first place innermost
  at.forEach((s, place) => {
    const r = 13 + place * 14;
    const top = TOP - 2 - place * 14;
    const y = Y(place);
    const c = Math.min(r, 14);
    out.push(
      line(
        s,
        `M${R} ${y}H${R + r - c}Q${R + r} ${y} ${R + r} ${y - c}V${top + c}Q${R + r} ${top} ${R + r - c} ${top}` +
          `H${LEFT - r + c}Q${LEFT - r} ${top} ${LEFT - r} ${top + c}V${y - c}Q${LEFT - r} ${y} ${LEFT - r + c} ${y}H${LEFT}`,
      ),
    );
  });
  const W = R + LEFT;
  const H = Y(n - 1) + 16;
  const svg = `<svg viewBox="0 0 ${W} ${H}" width="${W}" height="${H}" role="img" aria-label="${label}">${out.join("")}</svg>`;
  return { svg, W, H, strands: at };
};
