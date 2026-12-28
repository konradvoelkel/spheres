//! Ext of the mod 2 Moore spectrum S/2, and the maps to it from E2 of the
//! odd spheres.
//!
//! Let M be the cohomology of S/2, with u in degree 0 and v = Sq^1 u, and P
//! the resolution of the stable sphere. The lift τ: P_f -> P_{f-1} of h_0
//! makes R = P u + P v, d(g u) = (dg) u + τ(g) v, a resolution of M.
//!
//! The first homology of Ω² P(2n+1) is M, with u in the degree 2n: it is the
//! fibre of the double suspension in its lowest two cells. So there is a map
//! φ: R -> Ω² P(2n+1), up by one. Its dual takes a class of S^{2n+1} in stem
//! s and filtration f to Ext of S/2 in stem s - 2n + 1 and filtration f - 1.

use std::collections::{BTreeMap, HashMap};

use crate::linear::{Echelon, Matrix, ones};
use crate::parallel::parallel_map;
use crate::resolution::{Element, Free, Spheres, Term, apply, differential};

/// The values on the generators of P times one cell, by filtration.
type Values = Vec<Vec<Element>>;

pub struct Moore<'a> {
    spheres: &'a Spheres,
    tau: Values,
    /// `phi[n]`, on the cells u and v.
    phi: Vec<[Values; 2]>,
}

/// A basis of Ext of S/2 in one place. The first classes come from the
/// sphere: the generators `bottom` of P. The others are given by their
/// images on the top cell, sums of generators of P in stem s - 1.
pub struct Place {
    pub bottom: Vec<usize>,
    pub top: Vec<Vec<usize>>,
    hit: Echelon,
    basis: Matrix,
}

/// A cell of S/2 (0 for u, 1 for v), a filtration and a generator of P.
type Cell = (usize, usize, usize);

/// A class of Ext of S/2 and its lift to a chain map from R to P.
struct Lift {
    f: usize,
    t: usize,
    index: usize,
    cell: usize,
    on: Vec<usize>,
    values: HashMap<Cell, Element>,
}

pub struct Product {
    /// Filtration, stem + filtration, number in the place.
    pub left: (usize, usize, usize),
    /// Filtration and generator of the stable sphere.
    pub right: (usize, usize),
    pub image: Vec<u32>,
}

impl Place {
    /// The coordinates of cocycles, modulo what h_0 hits.
    fn coordinates(&self, rows: Vec<Vec<u64>>) -> Vec<Vec<u32>> {
        let skip = self.hit.rank();
        let (kernel, solutions) = self.basis.solve(&rows);
        assert!(kernel.is_empty());
        solutions
            .into_iter()
            .map(|x| {
                ones(&x.expect("an element that is no cocycle"))
                    .filter(|&i| i >= skip)
                    .map(|i| (i - skip) as u32)
                    .collect()
            })
            .collect()
    }
}

impl<'a> Moore<'a> {
    pub fn new(spheres: &'a Spheres) -> Self {
        let top = spheres.top;
        let mut out = Self {
            spheres,
            tau: vec![Vec::new(); top + 2],
            phi: vec![[vec![Vec::new(); top + 2], vec![Vec::new(); top + 2]]; top / 2 + 1],
        };
        out.tau[0].push(Vec::new());
        for t in 1..=top {
            out.lift_tau(t);
        }
        for t in 0..=top {
            // the values on g u use those on h_0-multiples of v in the same degree
            out.lift_phi(t, 1);
            out.lift_phi(t, 0);
        }
        out
    }

    /// Homological degree f of Ω² P(2n+1).
    fn target(&self, n: usize, f: usize) -> Free<'_> {
        self.spheres.omega_by(2, 2 * n + 1, f)
    }

    fn lift_tau(&mut self, t: usize) {
        let s = self.spheres;
        let n = s.top;
        let filtrations: Vec<usize> = (1..=t)
            .filter(|&f| !s.in_degree(n, f, t).is_empty())
            .collect();
        let new = parallel_map(s.threads, &filtrations, |&f| {
            let new = &s.generators[n][f][s.in_degree(n, f, t)];
            if f == 1 {
                let value = |_| {
                    if t == 1 {
                        vec![Term::new(0, 0)]
                    } else {
                        Vec::new()
                    }
                };
                return new.iter().map(value).collect();
            }
            let target = s.free(n, f - 2);
            let words = target.layout(&s.alg, t - 1).dimension.div_ceil(64);
            let right: Vec<Vec<u64>> = new
                .iter()
                .map(|g| {
                    let mut row = vec![0; words];
                    let from = &s.generators[n][f - 1];
                    apply_down(s, from, &self.tau[f - 1], &g.d, (target, t - 1), &mut row);
                    row
                })
                .collect();
            s.lift(s.free(n, f - 1), target, t - 1, &right)
        });
        for (&f, found) in filtrations.iter().zip(new) {
            self.tau[f].extend(found);
        }
    }

    /// The values of φ in the degree t, on the generators times one cell.
    fn lift_phi(&mut self, t: usize, cell: usize) {
        let s = self.spheres;
        let stable = s.top;
        let mut cells = Vec::new();
        for n in 1..=t / 2 {
            for f in 0..=t - 2 * n {
                let low = 2 * n + cell;
                if low <= t && 2 * n < s.top {
                    let generators = s.in_degree(stable, f, t - low);
                    if !generators.is_empty() {
                        cells.push((n, f, generators));
                    }
                }
            }
        }
        cells.sort_by_key(|&(n, f, _)| (f.abs_diff(3), n));
        let new = parallel_map(s.threads, &cells, |&(n, f, ref generators)| {
            if f == 0 {
                if cell == 1 {
                    // φ(v) = Sq^1 φ(u)
                    let source = self.target(n, 1);
                    let layout = source.layout(&s.alg, t);
                    let mut row = vec![0; layout.dimension.div_ceil(64)];
                    source.add_multiple(
                        &s.alg,
                        (0, t - 1),
                        &self.phi[n][0][0][0],
                        t,
                        &layout,
                        &mut row,
                    );
                    return vec![source.terms(&layout, &row)];
                }
                // Sq^{2n} is 0 on the bottom class of Ω² P(2n+1), but not on
                // the one of P(2n+1): lift it there
                let whole = s.free(2 * n + 1, 0);
                let dimension = whole.layout(&s.alg, t).dimension;
                let mut row = vec![0u64; dimension.div_ceil(64)];
                row[(dimension - 1) / 64] |= 1 << ((dimension - 1) % 64);
                let mut found = s.lift(s.free(2 * n + 1, 1), whole, t, &[row]);
                let target = self.target(n, 1);
                found[0].retain(|x| x.index() < target.part(&s.alg, x.generator(), t));
                return found;
            }
            let target = self.target(n, f);
            let words = target.layout(&s.alg, t).dimension.div_ceil(64);
            let from = &s.generators[stable];
            let to = (target, t);
            let mut right = Vec::new();
            for g in generators.clone() {
                let mut row = vec![0; words];
                let d = &from[f][g].d;
                let on = &self.phi[n][cell][f - 1];
                apply(&s.alg, &from[f - 1], on, 2 * n + cell, d, to, &mut row);
                if cell == 0 {
                    let d = &self.tau[f][g];
                    let on = &self.phi[n][1][f - 1];
                    apply(&s.alg, &from[f - 1], on, 2 * n + 1, d, to, &mut row);
                }
                right.push(row);
            }
            s.lift(self.target(n, f + 1), target, t, &right)
        });
        for ((n, f, _), found) in cells.into_iter().zip(new) {
            self.phi[n][cell][f].extend(found);
        }
    }

    /// Ext of S/2 in filtration f and stem + filtration t.
    pub fn place(&self, f: usize, t: usize) -> Place {
        let s = self.spheres;
        let n = s.top;
        let u = s.in_degree(n, f, t);
        let v = if t > 0 {
            s.in_degree(n, f, t - 1)
        } else {
            0..0
        };
        // h_0 on the classes of P in filtration f - 1
        let mut hit = Matrix::new(0, u.len()).echelon();
        if f > 0 && t > 0 {
            for x in s.in_degree(n, f - 1, t - 1) {
                hit.insert(self.h0(f - 1, x, u.clone()));
            }
        }
        let mut known = hit.clone();
        let mut bottom = Vec::new();
        for i in 0..u.len() {
            let mut row = vec![0; u.len().div_ceil(64)];
            row[i / 64] |= 1 << (i % 64);
            if known.insert(row) {
                bottom.push(u.start + i);
            }
        }
        // the kernel of h_0 on filtration f
        let to = s.in_degree(n, f + 1, t);
        let mut m = Matrix::new(v.len(), to.len());
        for (i, x) in v.clone().enumerate() {
            m.row_mut(i).copy_from_slice(&self.h0(f, x, to.clone()));
        }
        let (kernel, _) = m.solve(&[]);
        let top: Vec<Vec<usize>> = kernel
            .iter()
            .map(|x| ones(x).map(|i| v.start + i).collect())
            .collect();
        // for the coordinates: what is hit, then the basis
        let columns = u.len() + v.len();
        let hits: Vec<Vec<u64>> = hit.rows().to_vec();
        let mut basis = Matrix::new(hits.len() + bottom.len() + top.len(), columns);
        for (i, row) in hits.iter().enumerate() {
            ones(row).for_each(|j| basis.flip(i, j));
        }
        for (i, g) in bottom.iter().enumerate() {
            basis.flip(hits.len() + i, g - u.start);
        }
        for (i, x) in top.iter().enumerate() {
            x.iter()
                .for_each(|g| basis.flip(hits.len() + bottom.len() + i, u.len() + g - v.start));
        }
        Place {
            bottom,
            top,
            hit,
            basis,
        }
    }

    /// The product of the generator x of P in filtration f with h_0.
    fn h0(&self, f: usize, x: usize, to: std::ops::Range<usize>) -> Vec<u64> {
        let mut row = vec![0; to.len().div_ceil(64)];
        for (i, g) in to.enumerate() {
            let value = &self.tau[f + 1][g];
            if value
                .iter()
                .filter(|y| y.generator() == x && y.index() == 0)
                .count()
                % 2
                == 1
            {
                // index 0 of the unit, not of another degree
                let s = self.spheres;
                if s.generators[s.top][f][x].t + 1 == s.generators[s.top][f + 1][g].t {
                    row[i / 64] |= 1 << (i % 64);
                }
            }
        }
        row
    }

    /// The products x y that are not 0, x in Ext of S/2 and y a generator of
    /// the stable sphere in a positive filtration.
    pub fn products(&self) -> Vec<Product> {
        let s = self.spheres;
        let top = s.top;
        let places: Vec<Vec<Place>> = (0..=top)
            .map(|f| {
                let ts: Vec<usize> = (0..=top).collect();
                parallel_map(s.threads, &ts, |&t| self.place(f, t))
            })
            .collect();
        let mut lifts: Vec<Lift> = Vec::new();
        for (f, by_degree) in places.iter().enumerate() {
            for (t, place) in by_degree.iter().enumerate() {
                let bottom = place.bottom.iter().map(|&g| (0, vec![g]));
                let all = bottom.chain(place.top.iter().map(|x| (1, x.clone())));
                lifts.extend(all.enumerate().map(|(index, (cell, on))| Lift {
                    f,
                    t,
                    index,
                    cell,
                    on,
                    values: HashMap::new(),
                }));
            }
        }
        let mut out = Vec::new();
        for v in 1..=top {
            let filtrations: Vec<usize> = (1..=v).collect();
            let inverses = parallel_map(s.threads, &filtrations, |&j| {
                let source = s.free(top, j);
                differential(&s.alg, source, s.free(top, j - 1), v, source.below(v + 1))
                    .quasi_inverse()
            });
            let found = parallel_map(s.threads, &lifts, |x| {
                if x.t + v > top {
                    return Vec::new();
                }
                let mut values = Vec::new();
                for (j, inverse) in (1..=v).zip(&inverses) {
                    for cell in [1, 0] {
                        if x.f + j > top {
                            continue;
                        }
                        for g in s.in_degree(top, x.f + j, x.t + v - cell) {
                            let value = self.lift_value(x, &values, (cell, x.f + j, g), v, inverse);
                            if !value.is_empty() {
                                values.push(((cell, x.f + j, g), value));
                            }
                        }
                    }
                }
                values
            });
            for (x, found) in lifts.iter_mut().zip(found) {
                for j in 1..=v.min(top - x.f) {
                    let u = s.in_degree(top, x.f + j, (x.t + v).min(top));
                    let mut products: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
                    for ((cell, f, g), value) in &found {
                        if *f != x.f + j {
                            continue;
                        }
                        let low = s.in_degree(top, *f, x.t + v - cell).start;
                        let column = g - low + cell * u.len();
                        for y in Spheres::bottom(&s.generators[top][j], v, value) {
                            products.entry(y).or_default().push(column);
                        }
                    }
                    for (y, columns) in products {
                        let place = &places[x.f + j][x.t + v];
                        let mut row = vec![0u64; place.basis.words()];
                        for c in columns {
                            row[c / 64] ^= 1 << (c % 64);
                        }
                        let image = place.coordinates(vec![row]).remove(0);
                        if !image.is_empty() {
                            out.push(Product {
                                left: (x.f, x.t, x.index),
                                right: (j, y),
                                image,
                            });
                        }
                    }
                }
                x.values.extend(found);
            }
        }
        out
    }

    /// The value of the lift of x on the generator g times a cell.
    fn lift_value(
        &self,
        x: &Lift,
        now: &[(Cell, Element)],
        (cell, f, g): Cell,
        v: usize,
        inverse: &Matrix,
    ) -> Element {
        let s = self.spheres;
        let top = s.top;
        let j = f - x.f;
        let target = s.free(top, j - 1);
        let layout = target.layout(&s.alg, v);
        let mut row = vec![0u64; layout.dimension.div_ceil(64)];
        let one = [Term::new(0, 0)];
        let nothing: Element = Vec::new();
        let below = &s.generators[top][f - 1];
        let mut add = |on: usize, d: &[Term]| {
            for term in d {
                let key = (on, f - 1, term.generator());
                let image: &[Term] = if j == 1 {
                    if on == x.cell && x.on.contains(&key.2) {
                        &one
                    } else {
                        &[]
                    }
                } else {
                    let new = || now.iter().find(|(k, _)| *k == key).map(|(_, e)| e);
                    x.values.get(&key).or_else(new).unwrap_or(&nothing)
                };
                if !image.is_empty() {
                    let by = (term.index(), below[key.2].t + on - x.t);
                    target.add_multiple(&s.alg, by, image, v, &layout, &mut row);
                }
            }
        };
        add(cell, &s.generators[top][f][g].d);
        if cell == 0 {
            add(1, &self.tau[f][g]);
        }
        if row.iter().all(|&w| w == 0) {
            return Vec::new();
        }
        let source = s.free(top, j);
        source.terms(&source.layout(&s.alg, v), &inverse.times(&row))
    }

    /// The image in Ext of S/2 of the generators of degree t of S^{2n+1} in
    /// filtration f + 1, in the basis of `place(f, t - 2n)`.
    pub fn images(&self, n: usize, f: usize, t: usize, place: &Place) -> Vec<Vec<u32>> {
        let s = self.spheres;
        let xs = s.in_degree(2 * n + 1, f + 1, t);
        let u = s.in_degree(s.top, f, t - 2 * n);
        let v = if t > 2 * n {
            s.in_degree(s.top, f, t - 2 * n - 1)
        } else {
            0..0
        };
        let mut rows = vec![vec![0u64; place.basis.words()]; xs.len()];
        for (cell, range, at) in [(0, u.clone(), 0), (1, v, u.len())] {
            for (column, g) in range.enumerate() {
                for x in
                    Spheres::bottom(&s.generators[2 * n + 1][f + 1], t, &self.phi[n][cell][f][g])
                {
                    let column = at + column;
                    rows[x - xs.start][column / 64] ^= 1 << (column % 64);
                }
            }
        }
        place.coordinates(rows)
    }
}

/// Like `apply`, for a map that lowers the degree by one.
fn apply_down(
    s: &Spheres,
    source: &[crate::resolution::Generator],
    images: &[Element],
    x: &[Term],
    (target, t): (Free, usize),
    row: &mut [u64],
) {
    let layout = target.layout(&s.alg, t);
    for term in x {
        let g = term.generator();
        if !images[g].is_empty() {
            let by = (term.index(), source[g].t - 1);
            target.add_multiple(&s.alg, by, &images[g], t, &layout, row);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const TOP: usize = 26;

    fn compute() -> Spheres {
        let mut s = Spheres::new(TOP, 4);
        (1..=TOP).for_each(|t| s.extend(t));
        s
    }

    fn add(images: &[Vec<u32>], classes: &[u32]) -> Vec<u32> {
        let mut out = std::collections::BTreeSet::new();
        for &c in classes {
            for &i in &images[c as usize] {
                if !out.remove(&i) {
                    out.insert(i);
                }
            }
        }
        out.into_iter().collect()
    }

    /// The map to S/2 is 0 on double suspensions, and followed by the top
    /// cell it is H, up to the stable sphere.
    #[test]
    fn kernel_and_top_cell() {
        let s = compute();
        let m = Moore::new(&s);
        let maps = s.maps();
        let (mut suspensions, mut hopf) = (0, 0);
        for n in 1..TOP / 2 {
            for f in 0..TOP {
                for t in 2 * n + 1..=TOP {
                    let xs = s.in_degree(2 * n + 1, f + 1, t);
                    let place = m.place(f, t - 2 * n);
                    let images = m.images(n, f, t, &place);
                    // E^2 from S^{2n-1}
                    for x in s.in_degree(2 * n - 1, f + 1, t) {
                        let mut twice = vec![0u32; xs.len()];
                        for &y in &maps.e[2 * n - 1][f + 1][x] {
                            for &z in &maps.e[2 * n][f + 1][y as usize] {
                                twice[z as usize - xs.start] ^= 1;
                            }
                        }
                        let on: Vec<u32> = (0..xs.len() as u32)
                            .filter(|&i| twice[i as usize] == 1)
                            .collect();
                        suspensions += on.len();
                        assert!(add(&images, &on).is_empty(), "S^{} ({f}, {t})", 2 * n + 1);
                    }
                    // H to S^{4n+1}, which is stable here
                    if 4 * n + 1 < TOP {
                        continue;
                    }
                    for (x, image) in xs.zip(&images) {
                        let mut top = std::collections::BTreeSet::new();
                        for &i in image {
                            if let Some(j) = (i as usize).checked_sub(place.bottom.len()) {
                                for &g in &place.top[j] {
                                    if !top.remove(&(g as u32)) {
                                        top.insert(g as u32);
                                    }
                                }
                            }
                        }
                        let mut h: Vec<u32> = maps.h[2 * n][f + 1][x].clone();
                        h.sort_unstable();
                        hopf += h.len();
                        assert_eq!(top.into_iter().collect::<Vec<_>>(), h);
                    }
                }
            }
        }
        assert!(suspensions > 100 && hopf > 5, "{suspensions} {hopf}");
    }
}
