//! Compositions on E2.
//!
//! A class x of S^n in filtration f and stem s is a map from P(n), degree f,
//! to the module of the sphere S^m with m = n + s + f. It lifts to a chain
//! map from P(n) to P(m) that lowers the homological degree by f. The product
//! of x with a class y of S^m is y after that map. The composition of x with
//! a class y of S^{n+s} is the product with the f-fold suspension of y.

use std::collections::BTreeMap;

use crate::linear::Matrix;
use crate::parallel::parallel_map;
use crate::resolution::{Maps, Spheres, Term, differential};

/// The class x: sphere, filtration, number among the generators.
type Class = (usize, usize, usize);

/// By j, the values on the generators of filtration f + j.
type ChainMap = Vec<Vec<Box<[Term]>>>;

pub struct Lifts<'a> {
    spheres: &'a Spheres,
    /// `values[n][f][i][j]`: the lift of generator i of S^n, filtration f, on
    /// the generators of filtration f + j, from its own degree on. For j = 0
    /// it is left out: 1 on x itself, 0 on the others.
    values: Vec<Vec<Vec<ChainMap>>>,
}

pub struct Composition {
    pub left: (usize, usize),
    pub right: (usize, usize),
    pub image: Vec<u32>,
}

impl<'a> Lifts<'a> {
    pub fn new(spheres: &'a Spheres) -> Self {
        let top = spheres.top;
        let mut values = Vec::new();
        for (n, by_filtration) in spheres.generators.iter().enumerate() {
            let mut of_sphere = vec![Vec::new()];
            for (f, classes) in by_filtration.iter().enumerate().skip(1) {
                let start = |t: usize| -> ChainMap {
                    // 0 on the generators in the degree of x itself
                    let count = |j| spheres.in_degree(n, f + j, t).len();
                    let mut out = vec![Vec::new()];
                    out.extend((1..=top - t).map(|j| vec![Box::default(); count(j)]));
                    out
                };
                of_sphere.push(classes.iter().map(|x| start(x.t)).collect());
            }
            values.push(of_sphere);
        }
        Self { spheres, values }
    }

    /// The first generator of S^n in filtration f of degree at least t.
    fn first(&self, n: usize, f: usize, t: usize) -> usize {
        self.spheres.generators[n][f].partition_point(|g| g.t < t)
    }

    /// The values that raise stem + filtration by v, once those below are done.
    pub fn extend(&mut self, v: usize) {
        let s = self.spheres;
        // the lifts through one matrix together: by target sphere and degree
        let mut cells: BTreeMap<(usize, usize), Vec<Class>> = BTreeMap::new();
        for n in 1..=s.top {
            for f in 1..=s.top {
                for (i, x) in s.generators[n][f].iter().enumerate() {
                    if x.t + v > s.top {
                        break;
                    }
                    for j in 1..=v.min(s.top - f) {
                        if !s.in_degree(n, f + j, x.t + v).is_empty() {
                            let m = s.stand_in(n + x.t);
                            cells.entry((m, j)).or_default().push((n, f, i));
                        }
                    }
                }
            }
        }
        // P(m) is 0 in filtrations above the degree
        for (n, by_filtration) in self.values.iter_mut().enumerate() {
            for (f, classes) in by_filtration.iter_mut().enumerate() {
                for (i, values) in classes.iter_mut().enumerate() {
                    let t = s.generators[n][f][i].t;
                    for (j, values) in values.iter_mut().enumerate().skip(v + 1) {
                        let more = if t + v > s.top {
                            0
                        } else {
                            s.in_degree(n, f + j, t + v).len()
                        };
                        values.resize_with(values.len() + more, Box::default);
                    }
                }
            }
        }
        let keys: Vec<(usize, usize)> = cells.keys().copied().collect();
        let inverses = parallel_map(s.threads, &keys, |&(m, j)| {
            let source = s.free(m, j);
            differential(&s.alg, source, s.free(m, j - 1), v, source.below(v + 1)).quasi_inverse()
        });
        let mut work: Vec<((usize, usize), &Matrix, &[Class])> = Vec::new();
        for ((&key, classes), inverse) in cells.iter().zip(&inverses) {
            work.extend(classes.chunks(64).map(|c| (key, inverse, c)));
        }
        let found = parallel_map(s.threads, &work, |&((m, j), inverse, classes)| {
            classes
                .iter()
                .map(|&x| self.lift(x, (m, j), v, inverse))
                .collect::<Vec<_>>()
        });
        for (&((_, j), _, classes), found) in work.iter().zip(found) {
            for (&(n, f, i), found) in classes.iter().zip(found) {
                self.values[n][f][i][j].extend(found);
            }
        }
    }

    fn lift(
        &self,
        (n, f, i): Class,
        (m, j): (usize, usize),
        v: usize,
        inverse: &Matrix,
    ) -> Vec<Box<[Term]>> {
        let s = self.spheres;
        let t = s.generators[n][f][i].t;
        let below = &s.generators[n][f + j - 1];
        let first = self.first(n, f + j - 1, t);
        let target = s.free(m, j - 1);
        let layout = target.layout(&s.alg, v);
        let source = s.free(m, j);
        let source_layout = source.layout(&s.alg, v);
        let one = [Term::new(0, 0)];
        let values = &self.values[n][f][i];
        s.generators[n][f + j][s.in_degree(n, f + j, t + v)]
            .iter()
            .map(|h| {
                let mut row = vec![0u64; layout.dimension.div_ceil(64)];
                for term in h.d.iter().filter(|term| term.generator() >= first) {
                    let g = term.generator();
                    let image: &[Term] = match j {
                        1 if g == i => &one,
                        1 => continue,
                        _ => &values[j - 1][g - first],
                    };
                    let by = (term.index(), below[g].t - t);
                    target.add_multiple(&s.alg, by, image, v, &layout, &mut row);
                }
                if row.iter().all(|&w| w == 0) {
                    return Box::default();
                }
                source
                    .terms(&source_layout, &inverse.times(&row))
                    .into_boxed_slice()
            })
            .collect()
    }

    /// The compositions that are not 0, for all classes x of S^n and y of
    /// S^{n+s} in positive filtrations.
    pub fn compositions(&self, maps: &Maps, n: usize) -> Vec<Composition> {
        let s = self.spheres;
        let mut out = Vec::new();
        for (f, classes) in self.values[n].iter().enumerate().skip(1) {
            for (i, by_filtration) in classes.iter().enumerate() {
                let t = s.generators[n][f][i].t;
                let m = s.stand_in(n + t);
                let low = s.stand_in(n + t - f);
                for (j, values) in by_filtration.iter().enumerate().skip(1) {
                    let first = self.first(n, f + j, t);
                    // the products with the classes of S^m
                    let mut products: BTreeMap<usize, Vec<u32>> = BTreeMap::new();
                    for (at, value) in values.iter().enumerate() {
                        let h = first + at;
                        let v = s.generators[n][f + j][h].t - t;
                        for g in Spheres::bottom(&s.generators[m][j], v, value) {
                            products.entry(g).or_default().push(h as u32);
                        }
                    }
                    if products.is_empty() {
                        continue;
                    }
                    for y in 0..s.generators[low][j].len() {
                        let mut image: Vec<u32> = suspended(maps, (low, j, y), m)
                            .iter()
                            .filter_map(|g| products.get(g))
                            .flatten()
                            .copied()
                            .collect();
                        cancel(&mut image);
                        if !image.is_empty() {
                            out.push(Composition {
                                left: (f, i),
                                right: (j, y),
                                image,
                            });
                        }
                    }
                }
            }
        }
        out
    }
}

/// The image of a class on the sphere S^m, by its generators.
fn suspended(maps: &Maps, (n, f, i): Class, m: usize) -> Vec<usize> {
    let mut now = vec![i as u32];
    for k in n..m {
        now = now
            .iter()
            .flat_map(|&i| &maps.e[k][f][i as usize])
            .copied()
            .collect();
        cancel(&mut now);
    }
    now.into_iter().map(|i| i as usize).collect()
}

/// Sorts, and removes what occurs an even number of times.
pub fn cancel(list: &mut Vec<u32>) {
    list.sort_unstable();
    let mut kept: Vec<u32> = Vec::new();
    for &x in list.iter() {
        if kept.last() == Some(&x) {
            kept.pop();
        } else {
            kept.push(x);
        }
    }
    *list = kept;
}

impl Lifts<'_> {
    /// The number of values and of their terms, to judge the need of memory.
    pub fn size(&self) -> (usize, usize) {
        let all = || self.values.iter().flatten().flatten().flatten().flatten();
        (all().count(), all().map(|x| x.len()).sum())
    }
}

#[cfg(test)]
mod tests {
    use std::collections::HashMap;

    use super::*;

    type Table = HashMap<(Class, (usize, usize)), Vec<u32>>;

    fn sum(images: impl Iterator<Item = Vec<u32>>) -> Vec<u32> {
        let mut all: Vec<u32> = images.flatten().collect();
        cancel(&mut all);
        all
    }

    /// The compositions to a small degree obey the rules they must.
    #[test]
    fn rules() {
        let top = 22;
        let mut s = Spheres::new(top, 4);
        (1..=top).for_each(|t| s.extend(t));
        let maps = s.maps();
        let mut lifts = Lifts::new(&s);
        (1..top).for_each(|v| lifts.extend(v));
        let mut table = Table::new();
        for n in 1..=top {
            for c in lifts.compositions(&maps, n) {
                table.insert(((n, c.left.0, c.left.1), c.right), c.image);
            }
        }
        let times = |x: Class, y: (usize, usize)| table.get(&(x, y)).cloned().unwrap_or_default();
        let t = |(n, f, i): Class| s.generators[s.stand_in(n)][f][i].t;
        let classes = |n: usize, most: usize| -> Vec<Class> {
            let n = s.stand_in(n);
            (1..=most)
                .flat_map(|f| {
                    let g = &s.generators[n][f];
                    (0..g.partition_point(|g| g.t <= most)).map(move |i| (n, f, i))
                })
                .collect()
        };
        let mut checked = [0; 4];
        for n in 1..top {
            for x in classes(n, top) {
                let stem = t(x) - x.1;
                for y in classes(n + stem, top - t(x)) {
                    let xy = times(x, (y.1, y.2));
                    let f = x.1 + y.1;
                    // (xy)z = x(yz)
                    for z in classes(n + stem + t(y) - y.1, top - t(x) - t(y)) {
                        let left = sum(xy.iter().map(|&i| times((n, f, i as usize), (z.1, z.2))));
                        let yz = times(y, (z.1, z.2));
                        let right = sum(yz.iter().map(|&i| times(x, (y.1 + z.1, i as usize))));
                        assert_eq!(left, right, "{x:?} {y:?} {z:?}");
                        checked[0] += usize::from(!left.is_empty());
                    }
                    // E(xy) = E(x) E(y)
                    let to = s.stand_in(n + stem + 1);
                    let ey = suspended(&maps, y, to.max(y.0));
                    let left = sum(xy.iter().map(|&i| maps.e[n][f][i as usize].clone()));
                    let right = sum(maps.e[n][x.1][x.2]
                        .iter()
                        .flat_map(|&i| {
                            ey.iter()
                                .map(move |&j| ((n + 1, x.1, i as usize), (y.1, j)))
                        })
                        .map(|(a, b)| times(a, b)));
                    assert_eq!(left, right, "E: {x:?} {y:?}");
                    checked[1] += usize::from(!left.is_empty());
                    if n > 1 && x.1 > 0 {
                        // H(xy) = H(x) y, both on the sphere of y
                        let q = s.stand_in(2 * n - 1);
                        let left = sum(xy.iter().map(|&i| maps.h[n - 1][f][i as usize].clone()));
                        let hx = &maps.h[n - 1][x.1][x.2];
                        let right = if x.1 == 1 {
                            // H(x) is 0 or the identity
                            if hx.is_empty() {
                                Vec::new()
                            } else {
                                vec![y.2 as u32]
                            }
                        } else {
                            sum(hx
                                .iter()
                                .map(|&i| times((q, x.1 - 1, i as usize), (y.1, y.2))))
                        };
                        if 2 * n - 1 <= top {
                            assert_eq!(left, right, "H: {x:?} {y:?}");
                            checked[2] += usize::from(!left.is_empty());
                        }
                    }
                }
            }
            // P(x E^2 y) = P(x) y for x on S^{2n+1}, y on S^{2n-1+s}
            if 2 * n + 1 > top {
                continue;
            }
            for x in classes(2 * n + 1, top - n - 1) {
                let stem = t(x) - x.1;
                let px = &maps.p[n][x.1][x.2];
                for y in classes(2 * n - 1 + stem, top - n - 1 - t(x)) {
                    let to = s.stand_in(2 * n + 1 + stem);
                    let left = sum(suspended(&maps, y, to).into_iter().flat_map(|j| {
                        times(x, (y.1, j))
                            .into_iter()
                            .map(|i| maps.p[n][x.1 + y.1][i as usize].clone())
                            .collect::<Vec<_>>()
                    }));
                    let right = sum(px
                        .iter()
                        .map(|&i| times((n, x.1 + 2, i as usize), (y.1, y.2))));
                    assert_eq!(left, right, "P: {x:?} {y:?}");
                    checked[3] += usize::from(!left.is_empty());
                }
            }
        }
        assert!(checked.iter().all(|&c| c > 100), "{checked:?}");
    }
}
