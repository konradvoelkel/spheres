//! The cohomology of Hom_A(P, F_2[tau, rho]): the rho-Bockstein differentials and Ext as an
//! F_2[rho]-module, coweight by coweight. A cochain is a set of generators of the resolution.

use crate::algebra::Algebra;
use crate::bits::{Bits, Reduced, Tracked};
use crate::resolution::Generator;
use std::collections::HashMap;

pub type Stages = [Vec<Generator>];

/// The stem of the generator g of filtration f.
pub fn stem(stages: &Stages, f: usize, g: usize) -> i32 {
    stages[f][g].t - f as i32
}

/// The exponent of tau at that generator in a cochain of the coweight c.
fn tau(stages: &Stages, c: i32, f: usize, g: usize) -> i32 {
    let generator = &stages[f][g];
    c - (generator.t - f as i32 - generator.w)
}

/// Those generators with a power of tau >= 0, the high stems first.
fn generators(stages: &Stages, c: i32, f: usize) -> Vec<usize> {
    let mut some: Vec<usize> = (0..stages[f].len())
        .filter(|&g| tau(stages, c, f, g) >= 0)
        .collect();
    some.sort_by_key(|&g| (-stem(stages, f, g), g));
    some
}

/// The coboundary of every generator of filtration f in the coweight c (0 where tau < 0).
fn coboundaries(alg: &mut Algebra, stages: &Stages, c: i32, f: usize) -> Vec<Bits> {
    let mut out = vec![Bits::default(); stages[f].len()];
    for (h, generator) in stages[f + 1].iter().enumerate() {
        for &(s, g) in &generator.boundary {
            let n = tau(stages, c, f, g as usize);
            if n >= 0 && alg.on_tau(s, n) {
                out[g as usize].flip(h);
            }
        }
    }
    out
}

/// (source, cochain, target cocycle, length) for each bar from filtration f to f + 1.
pub fn bars(alg: &mut Algebra, stages: &Stages, c: i32, f: usize) -> Vec<(usize, Bits, Bits, i32)> {
    if f + 1 >= stages.len() {
        return vec![];
    }
    let mut order: Vec<usize> = (0..stages[f + 1].len()).collect();
    order.sort_by_key(|&h| (-stem(stages, f + 1, h), h));
    let mut rank = vec![0; order.len()];
    for (i, &h) in order.iter().enumerate() {
        rank[h] = i;
    }
    let d = coboundaries(alg, stages, c, f);
    let mut table = Tracked::default();
    let mut out = vec![];
    for g in generators(stages, c, f) {
        let mut y = Bits::default();
        for h in d[g].ones() {
            y.flip(rank[h]);
        }
        let mut x = Bits::unit(g);
        table.reduce(&mut y, &mut x);
        if let Some(l) = y.lead() {
            let last = order[l];
            let length = stem(stages, f + 1, last) - stem(stages, f, g) + 1;
            let mut target = Bits::default();
            for i in y.ones() {
                target.flip(order[i]);
            }
            table.put(y, x.clone());
            out.push((g, x, target, length));
        }
    }
    out
}

/// A generator of Ext over F_2[rho] with the power of rho that kills it (None: free).
pub type Class = (Bits, Option<i32>);

/// Ext in one coweight.
pub struct Basis {
    pub coweight: i32,
    top: i32,
    ends: HashMap<(usize, i32), Vec<(Bits, i32)>>,
    d: HashMap<(i32, usize), Vec<Bits>>,
    cocycles: HashMap<(usize, i32), Vec<Bits>>,
    classes: HashMap<(usize, i32), Vec<Class>>,
}

impl Basis {
    pub fn new(alg: &mut Algebra, stages: &Stages, coweight: i32) -> Basis {
        let mut ends: HashMap<(usize, i32), Vec<(Bits, i32)>> = HashMap::new();
        // the coboundary lowers the stem, so the bars come from the coweight above
        for f in 0..stages.len() - 1 {
            for (_, _, y, r) in bars(alg, stages, coweight + 1, f) {
                if r != 0 {
                    let s = y
                        .ones()
                        .map(|h| stem(stages, f + 1, h))
                        .min()
                        .expect("a target");
                    ends.entry((f + 1, s)).or_default().push((y, r));
                }
            }
        }
        Basis {
            coweight,
            top: alg.top as i32,
            ends,
            d: HashMap::new(),
            cocycles: HashMap::new(),
            classes: HashMap::new(),
        }
    }

    fn coboundary(&mut self, alg: &mut Algebra, stages: &Stages, c: i32, f: usize) -> &[Bits] {
        self.d
            .entry((c, f))
            .or_insert_with(|| coboundaries(alg, stages, c, f))
    }

    /// A basis of the cocycles in a stem.
    fn cocycles(&mut self, alg: &mut Algebra, stages: &Stages, f: usize, s: i32) -> Vec<Bits> {
        if let Some(x) = self.cocycles.get(&(f, s)) {
            return x.clone();
        }
        let c = self.coweight;
        let d = self.coboundary(alg, stages, c, f);
        let mut table = Tracked::default();
        let mut out = vec![];
        for g in generators(stages, c, f) {
            if stem(stages, f, g) < s {
                continue;
            }
            let mut y = d[g].clone();
            let mut x = Bits::unit(g);
            table.reduce(&mut y, &mut x);
            if y.is_zero() {
                out.push(x);
            } else {
                table.put(y, x);
            }
        }
        self.cocycles.insert((f, s), out.clone());
        out
    }

    fn boundaries(&mut self, alg: &mut Algebra, stages: &Stages, f: usize, s: i32) -> Vec<Bits> {
        if f == 0 {
            return vec![];
        }
        let c = self.coweight + 1;
        let d = self.coboundary(alg, stages, c, f - 1);
        generators(stages, c, f - 1)
            .into_iter()
            .filter(|&g| stem(stages, f - 1, g) > s)
            .map(|g| d[g].clone())
            .collect()
    }

    /// The generators in a degree.
    pub fn at(&mut self, alg: &mut Algebra, stages: &Stages, f: usize, s: i32) -> Vec<Class> {
        if let Some(x) = self.classes.get(&(f, s)) {
            return x.clone();
        }
        let zero = self.boundaries(alg, stages, f, s);
        let above = self.cocycles(alg, stages, f, s + 1);
        let here = self.cocycles(alg, stages, f, s);
        let mut seen = Reduced::new(zero.iter().chain(&above));
        let mut out = vec![];
        let ends = self.ends.get(&(f, s)).map_or(&[][..], Vec::as_slice);
        let free = here.into_iter().map(|x| (x, None));
        for (x, r) in ends.iter().map(|(y, r)| (y.clone(), Some(*r))).chain(free) {
            if seen.insert(&x) {
                out.push((x, r));
            }
        }
        self.classes.insert((f, s), out.clone());
        out
    }

    /// A class as a sum of (stem of the generator, its number, power of rho).
    pub fn express(
        &mut self,
        alg: &mut Algebra,
        stages: &Stages,
        y: &Bits,
        f: usize,
        s: i32,
    ) -> Vec<(i32, usize, i32)> {
        let zero = Reduced::new(&self.boundaries(alg, stages, f, s));
        // an F_2-basis of Ext in the degree: rho^k times the generators of the stems above
        let mut basis = vec![];
        for t in s..=self.top - f as i32 {
            for (i, (x, r)) in self.at(alg, stages, f, t).into_iter().enumerate() {
                if r.is_none_or(|r| t - s < r) {
                    basis.push((x, t, i, t - s));
                }
            }
        }
        let mut table = Tracked::default();
        let reduce = |table: &Tracked, mut v: Bits, mut track: Bits| {
            v = zero.rest(&v);
            while let Some((x, t)) = v.lead().and_then(|l| table.get(l)) {
                v.add(x);
                v = zero.rest(&v);
                track.add(t);
            }
            (v, track)
        };
        for (i, (x, ..)) in basis.iter().enumerate() {
            let (v, track) = reduce(&table, x.clone(), Bits::unit(i));
            assert!(!v.is_zero(), "the generators are independent");
            table.put(v, track);
        }
        let (v, track) = reduce(&table, y.clone(), Bits::default());
        assert!(v.is_zero(), "not a class of this degree");
        track
            .ones()
            .map(|i| (basis[i].1, basis[i].2, basis[i].3))
            .collect()
    }
}
