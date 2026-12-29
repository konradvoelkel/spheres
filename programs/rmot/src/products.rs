//! All products in Ext by chain maps of the resolution, as `ext_motivic_r_products.py`.

use crate::algebra::Algebra;
use crate::bits::{Bits, Reduced, Tracked};
use crate::ext::{Basis, Stages};
use std::collections::HashMap;

/// One module P_k with the boundary to P_(k-1), and preimages under it.
struct Free {
    /// (degree, sequence, generator), sorted by degree, then the sequence as a word, then g.
    names: Vec<(i32, u32, u32)>,
    /// The row of Sq^s g is `row[g][s]`.
    row: Vec<Vec<usize>>,
    image: Vec<Bits>,
    /// The boundaries with degree - weight = e in echelon form, and the degree of each row.
    tables: HashMap<i32, (Tracked, usize)>,
}

impl Free {
    fn new(alg: &Algebra, stages: &Stages, k: usize) -> Free {
        let new = &stages[k];
        let mut names = vec![];
        for (g, generator) in new.iter().enumerate() {
            for s in 0..alg.end[alg.top - generator.t as usize] {
                names.push((alg.degree[s] as i32 + generator.t, s as u32, g as u32));
            }
        }
        names.sort_by(|a, b| {
            (a.0, &alg.seqs[a.1 as usize], a.2).cmp(&(b.0, &alg.seqs[b.1 as usize], b.2))
        });
        let mut row: Vec<Vec<usize>> = new
            .iter()
            .map(|generator| vec![0; alg.end[alg.top - generator.t as usize]])
            .collect();
        for (i, &(_, s, g)) in names.iter().enumerate() {
            row[g as usize][s as usize] = i;
        }
        Free {
            names,
            row,
            image: vec![],
            tables: HashMap::new(),
        }
    }

    /// Sq^s times an element of this module of the bidegree (p, w).
    #[allow(clippy::too_many_arguments)]
    fn steenrod(
        &self,
        alg: &mut Algebra,
        stages: &Stages,
        k: usize,
        seq: &[u16],
        x: &Bits,
        mut p: i32,
        mut w: i32,
    ) -> Bits {
        let mut x = x.clone();
        for &a in seq.iter().rev() {
            let a = i32::from(a);
            let mut out = Bits::default();
            for r in x.ones() {
                let (_, j, h) = self.names[r];
                let generator = &stages[k][h as usize];
                let e = alg.tau_power(p - generator.t, w - generator.w, j);
                for &q in alg.past_tau(a, e).iter() {
                    for &z in alg.times(q, j).iter() {
                        out.flip(self.row[h as usize][z as usize]);
                    }
                }
            }
            x = out;
            p += a;
            w += a / 2;
        }
        x
    }

    /// The boundaries with degree - weight = e in echelon form, of the chains up to the degree
    /// p at least. The rows are entered in the order of the degree, as far as they are asked for.
    fn table(&mut self, alg: &Algebra, stages: &Stages, k: usize, e: i32, p: i32) -> &Tracked {
        let (table, next) = self.tables.entry(e).or_default();
        while let Some(&(q, s, g)) = self.names.get(*next) {
            if q > p {
                break;
            }
            if e <= q - alg.weight[s as usize] - stages[k][g as usize].w {
                let (mut x, mut track) = (self.image[*next].clone(), Bits::unit(*next));
                table.reduce(&mut x, &mut track);
                if !x.is_zero() {
                    table.put(x, track);
                }
            }
            *next += 1;
        }
        table
    }
}

/// The resolution with its modules, built as far as asked.
pub struct Modules {
    free: Vec<Free>,
}

impl Modules {
    pub fn new() -> Modules {
        Modules { free: vec![] }
    }

    fn need(&mut self, alg: &mut Algebra, stages: &Stages, k: usize) {
        while self.free.len() <= k {
            let n = self.free.len();
            let mut here = Free::new(alg, stages, n);
            if n > 0 {
                let below = &self.free[n - 1];
                let mut image: Vec<Bits> = vec![Bits::default(); here.names.len()];
                // in the order of the degree, so the rest of a sequence comes first
                for i in 0..here.names.len() {
                    let (p, s, g) = here.names[i];
                    let generator = &stages[n][g as usize];
                    image[i] = if s == 0 {
                        let mut v = Bits::default();
                        for &(t, h) in &generator.boundary {
                            v.flip(below.row[h as usize][t as usize]);
                        }
                        v
                    } else {
                        let rest = alg.rest(s);
                        let first = alg.seqs[s as usize][..1].to_vec();
                        let j = here.row[g as usize][rest as usize];
                        let w = generator.w + alg.weight[rest as usize];
                        let x = image[j].clone();
                        below.steenrod(alg, stages, n - 1, &first, &x, p - i32::from(first[0]), w)
                    };
                }
                here.image = image;
            }
            self.free.push(here);
        }
    }

    /// A chain of the bidegree (p, w) in P_k with the boundary y.
    fn preimage(
        &mut self,
        alg: &Algebra,
        stages: &Stages,
        k: usize,
        mut y: Bits,
        p: i32,
        w: i32,
    ) -> Bits {
        let table = self.free[k].table(alg, stages, k, p - w, p);
        let mut out = Bits::default();
        while let Some(l) = y.lead() {
            let (x, track) = table
                .get(l)
                .expect("the resolution is exact in each degree");
            y.add(x);
            out.add(track);
        }
        out
    }
}

/// The chain map over a cocycle of the degree (stem, f, coweight).
pub struct ChainMap {
    f: usize,
    t: i32,
    w: i32,
    coweight: i32,
    values: HashMap<(usize, usize), Bits>,
}

impl ChainMap {
    pub fn new(x: &Bits, stem: i32, f: usize, coweight: i32) -> ChainMap {
        ChainMap {
            f,
            t: stem + f as i32,
            w: stem - coweight,
            coweight,
            // 1 times the one generator of P_0 is the first row of P_0
            values: x.ones().map(|g| ((0, g), Bits::unit(0))).collect(),
        }
    }

    /// The image in P_k of the generator g of P_(f+k).
    fn value(
        &mut self,
        alg: &mut Algebra,
        stages: &Stages,
        m: &mut Modules,
        k: usize,
        g: usize,
    ) -> Bits {
        if let Some(v) = self.values.get(&(k, g)) {
            return v.clone();
        }
        if k == 0 {
            return Bits::default();
        }
        let generator = &stages[self.f + k][g];
        let (p, v) = (generator.t - self.t, generator.w - self.w);
        if p < 0 {
            return Bits::default();
        }
        m.need(alg, stages, k - 1);
        let mut y = Bits::default();
        for &(s, h) in &generator.boundary {
            let x = self.value(alg, stages, m, k - 1, h as usize);
            if x.is_zero() {
                continue;
            }
            let below = &stages[self.f + k - 1][h as usize];
            let seq = alg.seqs[s as usize].clone();
            y.add(&m.free[k - 1].steenrod(
                alg,
                stages,
                k - 1,
                &seq,
                &x,
                below.t - self.t,
                below.w - self.w,
            ));
        }
        let out = if y.is_zero() {
            Bits::default()
        } else {
            m.need(alg, stages, k);
            m.preimage(alg, stages, k, y, p, v)
        };
        self.values.insert((k, g), out.clone());
        out
    }

    /// The cocycle x y for a cocycle y of filtration k; generators of a stem below `least` are left out.
    #[allow(clippy::too_many_arguments)]
    pub fn times(
        &mut self,
        alg: &mut Algebra,
        stages: &Stages,
        m: &mut Modules,
        y: &Bits,
        k: usize,
        coweight: i32,
        least: i32,
    ) -> Bits {
        let mut out = Bits::default();
        if self.f + k >= stages.len() {
            return out;
        }
        m.need(alg, stages, k);
        for (g, generator) in stages[self.f + k].iter().enumerate() {
            let s = generator.t - (self.f + k) as i32;
            if s < least || s - generator.w > coweight + self.coweight {
                continue;
            }
            let value = self.value(alg, stages, m, k, g);
            let mut odd = false;
            for r in value.ones() {
                let (_, s, h) = m.free[k].names[r];
                if y.has(h as usize) {
                    let target = &stages[k][h as usize];
                    odd ^= alg.on_tau(s, coweight - (target.t - k as i32 - target.w));
                }
            }
            if odd {
                out.flip(g);
            }
        }
        out
    }
}

/// (coweight, stem, filtration, number in `Basis::at`)
pub type Name = (i32, i32, usize, usize);

/// (algebra generator, class, the terms (stem, number, power of rho))
pub type Product = (Name, Name, Vec<(i32, usize, i32)>);

/// Ext in the coweights <= `coweight`, filtrations 1 to `last` and stem + filtration <= `total`:
/// the F_2[rho]-generators, a set of algebra generators among them, and the product of each
/// algebra generator with each F_2[rho]-generator.
pub struct Products {
    pub classes: Vec<(Name, Bits, Option<i32>)>,
    pub generators: Vec<Name>,
    pub products: Vec<Product>,
}

pub fn products(
    alg: &mut Algebra,
    stages: &Stages,
    coweight: i32,
    last: usize,
    total: i32,
) -> Products {
    let mut basis: Vec<Basis> = (0..=coweight).map(|c| Basis::new(alg, stages, c)).collect();
    let mut out = Products {
        classes: vec![],
        generators: vec![],
        products: vec![],
    };
    let mut cocycle: HashMap<Name, Bits> = HashMap::new();
    for f in 1..=last.min(stages.len() - 2) {
        for c in 0..=coweight {
            for s in 0..=total - f as i32 {
                for (i, (x, r)) in basis[c as usize]
                    .at(alg, stages, f, s)
                    .into_iter()
                    .enumerate()
                {
                    cocycle.insert((c, s, f, i), x.clone());
                    out.classes.push(((c, s, f, i), x, r));
                }
            }
        }
    }
    let mut modules = Modules::new();
    let mut maps: Vec<ChainMap> = vec![];
    for f in 1..=last {
        let mut seen: HashMap<(i32, i32), Vec<Bits>> = HashMap::new();
        for (g, map) in out.generators.iter().zip(&mut maps) {
            for (x, y, _) in &out.classes {
                if x.2 != f - g.2 {
                    continue;
                }
                let (c, s) = (g.0 + x.0, g.1 + x.1);
                if c <= coweight && s + f as i32 <= total {
                    let z = map.times(alg, stages, &mut modules, y, x.2, x.0, s);
                    let terms = basis[c as usize].express(alg, stages, &z, f, s);
                    let mut visible = Bits::default();
                    for &(_, j, k) in &terms {
                        if k == 0 {
                            visible.flip(j);
                        }
                    }
                    out.products.push((*g, *x, terms));
                    seen.entry((c, s)).or_default().push(visible);
                }
            }
        }
        for (x, y, _) in &out.classes {
            if x.2 != f {
                continue;
            }
            let some = seen.entry((x.0, x.1)).or_default();
            if Reduced::new(some.iter()).insert(&Bits::unit(x.3)) {
                some.push(Bits::unit(x.3));
                out.generators.push(*x);
                maps.push(ChainMap::new(y, x.1, f, x.0));
            }
        }
    }
    out
}
