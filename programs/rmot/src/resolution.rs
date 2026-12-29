//! The minimal resolution, one free module after the other, in the order of
//! `scripts/tables/ext_motivic_r.py`, so that both choose the same generators.

use crate::algebra::Algebra;
use crate::bits::{Bits, Tracked};
use std::collections::BTreeMap;

/// A term Sq^s g.
pub type Term = (u32, u32);

#[derive(Clone)]
pub struct Generator {
    pub t: i32,
    pub w: i32,
    pub boundary: Vec<Term>,
}

/// For each e = degree - weight, by degree: the cycles.
type Cycles = Vec<BTreeMap<usize, Vec<Vec<Term>>>>;

/// One free module, built degree by degree over the last one.
struct Stage<'a> {
    old: &'a [Generator],
    /// The row of Sq^s g in the old module is `offset[g] + s`.
    offset: Vec<usize>,
    names: Vec<Term>,
    new: Vec<Generator>,
    /// `images[g][s - base]` is the boundary of Sq^s g.
    images: Vec<Vec<Bits>>,
    columns: Vec<Term>,
    echelon: Vec<Tracked>,
    found: Vec<Vec<(usize, Bits)>>,
}

impl<'a> Stage<'a> {
    fn new(alg: &Algebra, old: &'a [Generator]) -> Stage<'a> {
        let mut offset = vec![];
        let mut names = vec![];
        for (g, generator) in old.iter().enumerate() {
            offset.push(names.len());
            for s in 0..alg.end[alg.top - generator.t as usize] {
                names.push((s as u32, g as u32));
            }
        }
        Stage {
            old,
            offset,
            names,
            new: vec![],
            images: vec![],
            columns: vec![],
            echelon: (0..=alg.top).map(|_| Tracked::default()).collect(),
            found: vec![vec![]; alg.top + 1],
        }
    }

    fn vector(&self, x: &[Term]) -> Bits {
        let mut v = Bits::default();
        for &(s, g) in x {
            v.flip(self.offset[g as usize] + s as usize);
        }
        v
    }

    /// The boundary of Sq^s g.
    fn image(&mut self, alg: &mut Algebra, s: u32, g: usize) -> Bits {
        if s == 0 {
            return self.vector(&self.new[g].boundary);
        }
        let k = i32::from(alg.seqs[s as usize][0]);
        let rest = alg.rest(s);
        let p = self.new[g].t + alg.degree[rest as usize] as i32;
        let v = self.new[g].w + alg.weight[rest as usize];
        let mut out = Bits::default();
        let inner = self.images[g][rest as usize].clone();
        for r in inner.ones() {
            let (j, h) = self.names[r];
            let e = alg.tau_power(p - self.old[h as usize].t, v - self.old[h as usize].w, j);
            for &q in alg.past_tau(k, e).iter() {
                for &z in alg.times(q, j).iter() {
                    out.flip(self.offset[h as usize] + z as usize);
                }
            }
        }
        out
    }

    /// The columns Sq^s g of degree p, in every e where they and new generators can occur.
    fn enter(&mut self, alg: &mut Algebra, p: usize, g: usize) {
        let Some(d) = p.checked_sub(self.new[g].t as usize) else {
            return;
        };
        let from = if d == 0 { 0 } else { alg.end[d - 1] };
        for s in from..alg.end[d] {
            let image = self.image(alg, s as u32, g);
            assert_eq!(self.images[g].len(), s);
            self.images[g].push(image.clone());
            let column = Bits::unit(self.columns.len());
            self.columns.push((s as u32, g as u32));
            let last = p as i32 - alg.weight[s] - self.new[g].w;
            for e in p.div_ceil(2) as i32..=last {
                let e = e as usize;
                let (mut x, mut track) = (image.clone(), column.clone());
                self.echelon[e].reduce(&mut x, &mut track);
                if x.is_zero() {
                    self.found[e].push((p, track));
                } else {
                    self.echelon[e].put(x, track);
                }
            }
        }
    }

    /// New generators for the cycles that are no boundaries yet.
    fn cover(&mut self, alg: &mut Algebra, cycles: &Cycles, p: usize, e: usize) {
        for cycle in cycles[e].get(&p).map_or(&[][..], Vec::as_slice) {
            let mut x = self.vector(cycle);
            let mut track = Bits::default();
            self.echelon[e].reduce(&mut x, &mut track);
            if !x.is_zero() {
                let boundary = x.ones().map(|r| self.names[r]).collect();
                self.new.push(Generator {
                    t: p as i32,
                    w: p as i32 - e as i32,
                    boundary,
                });
                self.images.push(vec![]);
                self.enter(alg, p, self.new.len() - 1);
            }
        }
    }

    /// Builds the module; returns it and the cycles in it.
    fn run(mut self, alg: &mut Algebra, cycles: &Cycles) -> (Vec<Generator>, Cycles) {
        for p in 1..=alg.top {
            for g in 0..self.new.len() {
                self.enter(alg, p, g);
            }
            for e in (p.div_ceil(2)..=p).rev() {
                self.cover(alg, cycles, p, e);
            }
        }
        let mut out: Cycles = vec![BTreeMap::new(); self.found.len()];
        for (e, some) in self.found.iter().enumerate() {
            for (p, track) in some {
                out[e]
                    .entry(*p)
                    .or_default()
                    .push(track.ones().map(|c| self.columns[c]).collect());
            }
        }
        (self.new, out)
    }
}

/// The generators of a minimal resolution in the degrees <= top, with their boundaries.
pub fn resolution(alg: &mut Algebra) -> Vec<Vec<Generator>> {
    let mut cycles: Cycles = vec![BTreeMap::new(); alg.top + 1];
    for s in 1..alg.seqs.len() {
        let d = alg.degree[s];
        for e in d.div_ceil(2) as i32..=d as i32 - alg.weight[s] {
            cycles[e as usize]
                .entry(d)
                .or_default()
                .push(vec![(s as u32, 0)]);
        }
    }
    let mut stages = vec![vec![Generator {
        t: 0,
        w: 0,
        boundary: vec![],
    }]];
    while cycles.iter().any(|c| !c.is_empty()) {
        let stage = Stage::new(alg, stages.last().expect("not empty"));
        let (new, next) = stage.run(alg, &cycles);
        cycles = next;
        if !new.is_empty() {
            stages.push(new);
        }
    }
    stages
}
