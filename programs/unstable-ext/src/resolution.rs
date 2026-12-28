//! Minimal resolutions of the spheres in the category of unstable modules,
//! and the chain maps between them that induce E, H and P.
//!
//! Write P(n) for the minimal resolution of the module of S^n. A generator
//! in homological degree f and degree n + t is a class of E2 of S^n in
//! filtration f and stem t - f. All degrees below are relative to n.
//!
//! With Ω for the left adjoint of the suspension, Ω F(m) = F(m - 1), and
//! Ω P(n+1) has homology in two places only (the derived functors of Ω): the
//! module of S^n in homological degree 0, that of S^{2n+1} in degree 1. Hence:
//!
//! - `e`: Ω P(n+1) -> P(n) over the identity; its dual is E,
//! - `h`: P(2n+1) -> Ω P(n+1), up by one; its dual is H,
//! - `k`: P(2n+1) -> P(n), up by two, with dk + kd = eh.
//!
//! The cone of h resolves the module of S^n, and (e, k) compares it with
//! P(n). That gives the long exact sequence, and with it P.

use crate::algebra::Algebra;
use crate::linear::{Echelon, Matrix, add_at, ones};
use crate::parallel::parallel_map;

/// A basis element of a free module: element `index` of the algebra times a
/// generator, in one word.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Term(u32);

const INDEX_BITS: u32 = 12;

impl Term {
    pub fn new(generator: usize, index: usize) -> Self {
        assert!(index < 1 << INDEX_BITS && generator < 1 << (32 - INDEX_BITS));
        Self((generator as u32) << INDEX_BITS | index as u32)
    }

    pub fn generator(self) -> usize {
        (self.0 >> INDEX_BITS) as usize
    }

    pub fn index(self) -> usize {
        (self.0 & ((1 << INDEX_BITS) - 1)) as usize
    }
}

pub type Element = Vec<Term>;

pub struct Generator {
    /// Stem + filtration.
    pub t: usize,
    pub d: Element,
}

/// One homological degree of a resolution of S^n, or of its Ω.
#[derive(Clone, Copy)]
pub struct Free<'a> {
    generators: &'a [Generator],
    /// The generator in degree t spans F(bound + t).
    bound: usize,
}

pub struct Layout {
    offsets: Vec<usize>,
    pub dimension: usize,
}

impl Free<'_> {
    pub fn below(&self, t: usize) -> usize {
        self.generators.partition_point(|g| g.t < t)
    }

    pub fn part(&self, alg: &Algebra, generator: usize, t: usize) -> usize {
        let g = self.generators[generator].t;
        alg.dimension(t - g, self.bound + g)
    }

    pub fn layout(&self, alg: &Algebra, t: usize) -> Layout {
        let mut offsets = Vec::new();
        let mut dimension = 0;
        for i in 0..self.below(t + 1) {
            offsets.push(dimension);
            dimension += self.part(alg, i, t);
        }
        Layout { offsets, dimension }
    }

    /// Adds a · x to `row`; a is element `index` of degree t - t0, and x an
    /// element of degree t0.
    pub fn add_multiple(
        &self,
        alg: &Algebra,
        (index, t0): (usize, usize),
        x: &[Term],
        t: usize,
        layout: &Layout,
        row: &mut [u64],
    ) {
        for term in x {
            let g = term.generator();
            let count = self.part(alg, g, t);
            let product = alg.product(t - t0, index, t0 - self.generators[g].t, term.index());
            add_at(row, layout.offsets[g], product, count);
        }
    }

    pub fn terms(&self, layout: &Layout, row: &[u64]) -> Element {
        let mut generator = 0;
        ones(row)
            .map(|i| {
                while layout.offsets.get(generator + 1).is_some_and(|&o| o <= i) {
                    generator += 1;
                }
                Term::new(generator, i - layout.offsets[generator])
            })
            .collect()
    }
}

/// The matrix of d in degree t; a row for each basis element of `source`.
/// `count` is the number of generators of the source that are used.
pub fn differential(alg: &Algebra, source: Free, target: Free, t: usize, count: usize) -> Matrix {
    let layout = target.layout(alg, t);
    let rows = (0..count).map(|i| source.part(alg, i, t)).sum();
    let mut m = Matrix::new(rows, layout.dimension);
    let mut at = 0;
    for (i, g) in source.generators[..count].iter().enumerate() {
        for index in 0..source.part(alg, i, t) {
            target.add_multiple(alg, (index, g.t), &g.d, t, &layout, m.row_mut(at));
            at += 1;
        }
    }
    m
}

/// The value of a map on an element x of degree t. `images` are the values on
/// the generators; the one of a generator in degree g has degree g + shift.
pub fn apply(
    alg: &Algebra,
    source: &[Generator],
    images: &[Element],
    shift: usize,
    x: &[Term],
    (target, t): (Free, usize),
    row: &mut [u64],
) {
    let layout = target.layout(alg, t);
    for term in x {
        let g = term.generator();
        let by = (term.index(), source[g].t + shift);
        target.add_multiple(alg, by, &images[g], t, &layout, row);
    }
}

/// The values of a map on the generators, by homological degree.
type Map = Vec<Vec<Element>>;

pub struct Spheres {
    pub top: usize,
    pub threads: usize,
    pub alg: Algebra,
    /// `generators[n][f]` for 1 <= n <= top; `S^top` is stable in our range.
    pub generators: Vec<Vec<Vec<Generator>>>,
    e: Vec<Map>,
    h: Vec<Map>,
    k: Vec<Map>,
}

/// One class of E2: sphere, filtration, number among the generators.
type Images = Vec<Vec<Vec<Vec<u32>>>>;

pub struct Maps {
    /// `e[n][f][i]`: the image in S^{n+1} of generator i of S^n.
    pub e: Images,
    /// `h[n][f][i]`: the image in S^{2n+1}, filtration f - 1, of generator i
    /// of S^{n+1}.
    pub h: Images,
    /// `p[n][f][i]`: the image in S^n, filtration f + 2, of generator i of
    /// S^{2n+1}, for those whose image lies in the range.
    pub p: Images,
}

impl Spheres {
    pub fn new(top: usize, threads: usize) -> Self {
        let sphere = |_| {
            let mut all: Vec<Vec<Generator>> = (0..=top + 1).map(|_| Vec::new()).collect();
            all[0].push(Generator {
                t: 0,
                d: Vec::new(),
            });
            all
        };
        let empty = || vec![vec![Vec::new(); top + 2]; top + 1];
        let mut e = empty();
        for map in &mut e {
            map[0].push(vec![Term::new(0, 0)]);
        }
        Self {
            top,
            threads,
            alg: Algebra::new(top, threads),
            generators: (0..=top).map(sphere).collect(),
            e,
            h: empty(),
            k: empty(),
        }
    }

    /// The sphere whose resolution serves for S^n: beyond `top` all agree.
    pub fn stand_in(&self, n: usize) -> usize {
        n.min(self.top)
    }

    pub fn free(&self, n: usize, f: usize) -> Free<'_> {
        Free {
            generators: &self.generators[n][f],
            bound: n,
        }
    }

    /// Homological degree f of Ω P(n+1).
    fn omega(&self, n: usize, f: usize) -> Free<'_> {
        Free {
            generators: &self.generators[n + 1][f],
            bound: n,
        }
    }

    /// Homological degree f of Ω^k P(n).
    pub fn omega_by(&self, k: usize, n: usize, f: usize) -> Free<'_> {
        Free {
            generators: &self.generators[n][f],
            bound: n - k,
        }
    }

    /// The generators of degree t of S^n in filtration f.
    pub fn in_degree(&self, n: usize, f: usize, t: usize) -> std::ops::Range<usize> {
        let g = &self.generators[n][f];
        g.partition_point(|g| g.t < t)..g.partition_point(|g| g.t <= t)
    }

    /// Everything in the degree t, once all lower degrees are done.
    pub fn extend(&mut self, t: usize) {
        self.resolve(t);
        self.lift_h(t);
        self.lift_e(t);
        self.lift_k(t);
    }

    /// The matrix of d on the generators below t, from filtration f.
    fn old_differential(&self, n: usize, f: usize, t: usize) -> Matrix {
        let source = self.free(n, f);
        if f == 0 {
            return Matrix::new(source.layout(&self.alg, t).dimension, 0);
        }
        differential(&self.alg, source, self.free(n, f - 1), t, source.below(t))
    }

    fn resolve(&mut self, t: usize) {
        let mut cells: Vec<(usize, usize)> = (1..=self.top)
            .flat_map(|n| (0..=t).map(move |f| (n, f)))
            .collect();
        // the large ones first
        cells.sort_by_key(|&(n, f)| (f.abs_diff(3), self.top - n));
        let ranks = parallel_map(self.threads, &cells, |&(n, f)| {
            let m = self.old_differential(n, f, t);
            (m.rows, m.echelon().rank())
        });
        let mut kernel = vec![vec![0; t + 1]; self.top + 1];
        let mut image = kernel.clone();
        for (&(n, f), (rows, rank)) in cells.iter().zip(ranks) {
            kernel[n][f] = rows - rank;
            image[n][f] = rank;
        }
        cells.retain(|&(n, f)| f > 0 && kernel[n][f - 1] > image[n][f]);
        let new = parallel_map(self.threads, &cells, |&(n, f)| {
            let mut known: Echelon = self.old_differential(n, f, t).echelon();
            let (cycles, _) = self.old_differential(n, f - 1, t).solve(&[]);
            let target = self.free(n, f - 1);
            let layout = target.layout(&self.alg, t);
            let found: Vec<Element> = cycles
                .into_iter()
                .filter(|z| known.insert(z.clone()))
                .map(|z| target.terms(&layout, &z))
                .collect();
            assert_eq!(
                found.len(),
                kernel[n][f - 1] - image[n][f],
                "S^{n}, {f}, {t}"
            );
            found
        });
        for (&(n, f), found) in cells.iter().zip(new) {
            self.generators[n][f].extend(found.into_iter().map(|d| Generator { t, d }));
        }
    }

    /// Lifts the elements `right` of degree t through d: `source` -> `target`.
    pub fn lift(&self, source: Free, target: Free, t: usize, right: &[Vec<u64>]) -> Vec<Element> {
        let m = differential(&self.alg, source, target, t, source.below(t + 1));
        let layout = source.layout(&self.alg, t);
        let (_, solutions) = m.solve(right);
        solutions
            .into_iter()
            .map(|x| source.terms(&layout, &x.expect("a cycle that is no boundary")))
            .collect()
    }

    /// The values of `e` on the generators of degree t of P(n+1).
    fn lift_e(&mut self, t: usize) {
        let cells = self.cells(t, |n, f| (f > 0).then(|| self.in_degree(n + 1, f, t)));
        let new = parallel_map(self.threads, &cells, |&(n, f)| {
            let target = self.free(n, f - 1);
            let words = target.layout(&self.alg, t).dimension.div_ceil(64);
            let from = &self.generators[n + 1];
            let right: Vec<_> = from[f][self.in_degree(n + 1, f, t)]
                .iter()
                .map(|g| {
                    let mut row = vec![0; words];
                    let map = &self.e[n][f - 1];
                    apply(&self.alg, &from[f - 1], map, 0, &g.d, (target, t), &mut row);
                    row
                })
                .collect();
            self.lift(self.free(n, f), target, t, &right)
        });
        for (&(n, f), found) in cells.iter().zip(new) {
            self.e[n][f].extend(found);
        }
    }

    /// The cells (n, f) with generators, f <= t and n + 1 a sphere we have.
    fn cells(
        &self,
        t: usize,
        generators: impl Fn(usize, usize) -> Option<std::ops::Range<usize>>,
    ) -> Vec<(usize, usize)> {
        (1..self.top)
            .flat_map(|n| (0..=t).map(move |f| (n, f)))
            .filter(|&(n, f)| generators(n, f).is_some_and(|r| !r.is_empty()))
            .collect()
    }

    /// The values of `h` in the degree t of P(n+1).
    fn lift_h(&mut self, t: usize) {
        let cells = self.cells(t, |n, f| {
            (t > n).then(|| self.in_degree(self.stand_in(2 * n + 1), f, t - n - 1))
        });
        let new = parallel_map(self.threads, &cells, |&(n, f)| {
            if f == 0 {
                // Sq^{n+1} vanishes on the bottom class of Ω P(n+1), but not
                // on the one of P(n+1): lift it there
                let target = self.free(n + 1, 0);
                let dimension = target.layout(&self.alg, t).dimension;
                let mut row = vec![0u64; dimension.div_ceil(64)];
                row[(dimension - 1) / 64] |= 1 << ((dimension - 1) % 64);
                let source = self.free(n + 1, 1);
                let mut found = self.lift(source, target, t, &[row]);
                let omega = self.omega(n, 1);
                found[0].retain(|x| x.index() < omega.part(&self.alg, x.generator(), t));
                return found;
            }
            let target = self.omega(n, f);
            let words = target.layout(&self.alg, t).dimension.div_ceil(64);
            let q = self.stand_in(2 * n + 1);
            let from = &self.generators[q];
            let right: Vec<_> = from[f][self.in_degree(q, f, t - n - 1)]
                .iter()
                .map(|g| {
                    let mut row = vec![0; words];
                    let map = &self.h[n][f - 1];
                    apply(
                        &self.alg,
                        &from[f - 1],
                        map,
                        n + 1,
                        &g.d,
                        (target, t),
                        &mut row,
                    );
                    row
                })
                .collect();
            self.lift(self.omega(n, f + 1), target, t, &right)
        });
        for (&(n, f), found) in cells.iter().zip(new) {
            self.h[n][f].extend(found);
        }
    }

    /// The values of `k` in the degree t of P(n).
    fn lift_k(&mut self, t: usize) {
        let cells = self.cells(t, |n, f| {
            (t > n).then(|| self.in_degree(self.stand_in(2 * n + 1), f, t - n - 1))
        });
        let new = parallel_map(self.threads, &cells, |&(n, f)| {
            let target = self.free(n, f + 1);
            let words = target.layout(&self.alg, t).dimension.div_ceil(64);
            let q = self.stand_in(2 * n + 1);
            let from = &self.generators[q];
            let right: Vec<_> = self
                .in_degree(q, f, t - n - 1)
                .map(|i| {
                    let mut row = vec![0; words];
                    let middle = &self.generators[n + 1][f + 1];
                    let (e, eh) = (&self.e[n][f + 1], &self.h[n][f][i]);
                    apply(&self.alg, middle, e, 0, eh, (target, t), &mut row);
                    if f > 0 {
                        let map = &self.k[n][f - 1];
                        let d = &from[f][i].d;
                        apply(
                            &self.alg,
                            &from[f - 1],
                            map,
                            n + 1,
                            d,
                            (target, t),
                            &mut row,
                        );
                    }
                    row
                })
                .collect();
            self.lift(self.free(n, f + 2), target, t, &right)
        });
        for (&(n, f), found) in cells.iter().zip(new) {
            self.k[n][f].extend(found);
        }
    }

    /// The generators of degree t that occur in the value of a map.
    pub fn bottom(generators: &[Generator], t: usize, value: &[Term]) -> Vec<usize> {
        value
            .iter()
            .map(|x| x.generator())
            .filter(|&g| generators[g].t == t)
            .collect()
    }

    /// The maps on E2. Fails if they do not form a long exact sequence.
    pub fn maps(&self) -> Maps {
        let spheres: Vec<usize> = (0..self.top).collect();
        let all = parallel_map(self.threads, &spheres, |&n| self.maps_of(n));
        let mut out = Maps {
            e: Vec::new(),
            h: Vec::new(),
            p: Vec::new(),
        };
        for (e, h, p) in all {
            out.e.push(e);
            out.h.push(h);
            out.p.push(p);
        }
        out
    }

    #[allow(clippy::type_complexity)]
    fn maps_of(&self, n: usize) -> (Vec<Vec<Vec<u32>>>, Vec<Vec<Vec<u32>>>, Vec<Vec<Vec<u32>>>) {
        if n == 0 {
            return (Vec::new(), Vec::new(), Vec::new());
        }
        let (low, high) = (&self.generators[n], &self.generators[n + 1]);
        let q = &self.generators[self.stand_in(2 * n + 1)];
        let empty = |g: &Vec<Vec<Generator>>| -> Vec<Vec<Vec<u32>>> {
            g.iter().map(|x| vec![Vec::new(); x.len()]).collect()
        };
        let (mut e, mut h, mut k) = (empty(low), empty(high), empty(low));
        for f in 0..=self.top {
            for (i, value) in self.e[n][f].iter().enumerate() {
                for g in Self::bottom(&low[f], high[f][i].t, value) {
                    e[f][g].push(i as u32);
                }
            }
            for (i, value) in self.h[n][f].iter().enumerate() {
                for g in Self::bottom(&high[f + 1], q[f][i].t + n + 1, value) {
                    h[f + 1][g].push(i as u32);
                }
            }
            for (i, value) in self.k[n][f].iter().enumerate() {
                for g in Self::bottom(&low[f + 2], q[f][i].t + n + 1, value) {
                    k[f + 2][g].push(i as u32);
                }
            }
        }
        // P(x) is the y with E(y) = 0 and k(y) = x, up to the image of H
        let mut p: Vec<Vec<Vec<u32>>> = Vec::new();
        for f in 0..self.top {
            let mut images = Vec::new();
            for t in n + 1..=self.top {
                let xs = self.in_degree(self.stand_in(2 * n + 1), f, t - n - 1);
                let ys = self.in_degree(n, f + 2, t);
                let zs = self.in_degree(n + 1, f + 1, t);
                let es = self.in_degree(n + 1, f + 2, t);
                let columns = es.len() + xs.len();
                let mut m = Matrix::new(ys.len() + zs.len(), columns);
                for (row, y) in ys.clone().enumerate() {
                    e[f + 2][y]
                        .iter()
                        .for_each(|&i| m.flip(row, i as usize - es.start));
                    let at = es.len();
                    k[f + 2][y]
                        .iter()
                        .for_each(|&i| m.flip(row, at + i as usize - xs.start));
                }
                for (row, z) in zs.clone().enumerate() {
                    let (row, at) = (ys.len() + row, es.len());
                    h[f + 1][z]
                        .iter()
                        .for_each(|&i| m.flip(row, at + i as usize - xs.start));
                }
                let right: Vec<Vec<u64>> = (0..xs.len())
                    .map(|i| {
                        let mut row = vec![0; columns.div_ceil(64)];
                        row[(es.len() + i) / 64] |= 1 << ((es.len() + i) % 64);
                        row
                    })
                    .collect();
                let (kernel, solutions) = m.solve(&right);
                assert!(
                    kernel.iter().all(|x| ones(x).all(|i| i >= ys.len())),
                    "a class of S^{n} is lost: {f}, {t}"
                );
                images.extend(solutions.into_iter().map(|x| {
                    ones(&x.expect("a class of S^{2n+1} without image"))
                        .filter(|&i| i < ys.len())
                        .map(|i| (ys.start + i) as u32)
                        .collect::<Vec<_>>()
                }));
            }
            p.push(images);
        }
        (e, h, p)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn compute(top: usize) -> Spheres {
        let mut s = Spheres::new(top, 4);
        (1..=top).for_each(|t| s.extend(t));
        s
    }

    /// The rank of a map given by the images of a range of classes.
    fn rank(images: &[Vec<u32>]) -> usize {
        let columns = images.iter().flatten().max().map_or(0, |&m| m as usize + 1);
        let mut m = Matrix::new(images.len(), columns);
        for (i, image) in images.iter().enumerate() {
            image.iter().for_each(|&j| m.flip(i, j as usize));
        }
        m.echelon().rank()
    }

    #[test]
    fn d_squared_is_zero() {
        let s = compute(20);
        for n in 1..=s.top {
            for f in 2..=s.top {
                for g in &s.generators[n][f] {
                    let target = s.free(n, f - 2);
                    let mut row = vec![0; target.layout(&s.alg, g.t).dimension.div_ceil(64)];
                    let d: Vec<Element> =
                        s.generators[n][f - 1].iter().map(|g| g.d.clone()).collect();
                    let from = &s.generators[n][f - 1];
                    apply(&s.alg, from, &d, 0, &g.d, (target, g.t), &mut row);
                    assert!(row.iter().all(|&w| w == 0));
                }
            }
        }
    }

    #[test]
    fn long_exact_sequence() {
        let s = compute(26);
        let m = s.maps();
        for n in 1..s.top {
            let q = s.stand_in(2 * n + 1);
            for t in 1..=s.top {
                for f in 1..t {
                    let (low, high) = (s.in_degree(n, f, t), s.in_degree(n + 1, f, t));
                    let e = rank(&m.e[n][f][low.clone()]);
                    let h = rank(&m.h[n][f][high.clone()]);
                    assert_eq!(e + h, high.len(), "at S^{} ({f}, {t})", n + 1);
                    if t <= n {
                        assert_eq!(e, low.len());
                        continue;
                    }
                    let p = |f: usize| rank(&m.p[n][f][s.in_degree(q, f, t - n - 1)]);
                    let before = if f >= 2 { p(f - 2) } else { 0 };
                    assert_eq!(before + e, low.len(), "at S^{n} ({f}, {t})");
                    let quotient = s.in_degree(q, f - 1, t - n - 1).len();
                    assert_eq!(h + p(f - 1), quotient, "at S^{} ({f}, {t})", 2 * n + 1);
                }
            }
        }
    }

    #[test]
    fn known_classes() {
        let s = compute(12);
        let count = |n, stem, f| s.in_degree(n, f, stem + f).len();
        // S^1 has the tower of h_0 only
        assert!((1..12).all(|f| count(1, 0, f) == 1));
        assert!((1..9).all(|x| (1..=12 - x).all(|f| count(1, x, f) == 0)));
        // η on S^2 with the tower of π_3(S^2) = Z
        assert!((1..11).all(|f| count(2, 1, f) == 1));
        // π_6(S^3) = Z/4 at 2, π_8(S^5) = Z/8
        let column = |n, stem| (1..=12 - stem).map(|f| count(n, stem, f)).sum::<usize>();
        assert_eq!((column(3, 3), column(5, 3)), (2, 3));
    }
}
