//! A second computation of the few products and maps in the unstable Ext at 2 on which
//! `research/unstable-groups-plan.md` §24 rests, sharing no code with `unstable-ext`:
//! the admissible (Adem) basis, one minimal resolution for each sphere asked for, and
//! chain maps for suspensions and compositions.

use std::collections::HashMap;

type Bits = Vec<u64>;

fn zero(n: usize) -> Bits {
    vec![0; n.div_ceil(64)]
}
fn flip(v: &mut Bits, i: usize) {
    v[i / 64] ^= 1 << (i % 64);
}
fn add(a: &mut Bits, b: &Bits) {
    for (x, y) in a.iter_mut().zip(b) {
        *x ^= y;
    }
}
fn lead(v: &Bits) -> Option<usize> {
    v.iter()
        .rposition(|&w| w != 0)
        .map(|k| 64 * k + 63 - v[k].leading_zeros() as usize)
}
fn ones(v: &Bits) -> impl Iterator<Item = usize> + '_ {
    v.iter().enumerate().flat_map(|(k, &w)| {
        let mut w = w;
        std::iter::from_fn(move || {
            (w != 0).then(|| {
                let b = w.trailing_zeros() as usize;
                w &= w - 1;
                64 * k + b
            })
        })
    })
}

/// Rows in echelon form, each with the combination of inputs that gave it.
#[derive(Default)]
struct Echelon {
    rows: HashMap<usize, (Bits, Bits)>,
}
impl Echelon {
    /// Reduces v (and its tag) until its leading bit is new or v is 0.
    fn reduce(&self, v: &mut Bits, tag: &mut Bits) {
        while let Some(l) = lead(v) {
            let Some((r, t)) = self.rows.get(&l) else {
                break;
            };
            add(v, r);
            add(tag, t);
        }
    }
    /// True if v was independent of the rows.
    fn insert(&mut self, mut v: Bits, mut tag: Bits) -> Result<(), Bits> {
        self.reduce(&mut v, &mut tag);
        match lead(&v) {
            Some(l) => {
                self.rows.insert(l, (v, tag));
                Ok(())
            }
            None => Err(tag),
        }
    }
}

/// The admissible monomials Sq^I of the Steenrod algebra and the left products Sq^a Sq^I.
struct Algebra {
    basis: Vec<Vec<Vec<u8>>>,
    index: Vec<HashMap<Vec<u8>, u32>>,
    memo: HashMap<(u8, Vec<u8>), Vec<u32>>,
}

fn admissibles(deg: usize, max_first: usize) -> Vec<Vec<u8>> {
    if deg == 0 {
        return vec![vec![]];
    }
    let mut out = vec![];
    for i in 1..=deg.min(max_first) {
        // the rest starts with at most i/2 and has degree deg - i
        for rest in admissibles(deg - i, i / 2) {
            let mut m = vec![i as u8];
            m.extend(rest);
            out.push(m);
        }
    }
    out
}

fn odd(n: i64, k: i64) -> bool {
    k >= 0 && k <= n && n & k == k
}

impl Algebra {
    fn new(max: usize) -> Self {
        let basis: Vec<_> = (0..=max).map(|d| admissibles(d, d)).collect();
        let index = basis
            .iter()
            .map(|b| {
                b.iter()
                    .enumerate()
                    .map(|(i, m)| (m.clone(), i as u32))
                    .collect()
            })
            .collect();
        Algebra {
            basis,
            index,
            memo: HashMap::new(),
        }
    }

    /// Sq^a times an admissible monomial, as a sorted list of indices in the degree of the product.
    fn times(&mut self, a: u8, mono: &[u8]) -> Vec<u32> {
        let deg = a as usize + mono.iter().map(|&x| x as usize).sum::<usize>();
        if a == 0 {
            return vec![self.index[deg][mono]];
        }
        if mono.is_empty() || a as usize >= 2 * mono[0] as usize {
            let mut m = vec![a];
            m.extend_from_slice(mono);
            return vec![self.index[deg][&m]];
        }
        let key = (a, mono.to_vec());
        if let Some(r) = self.memo.get(&key) {
            return r.clone();
        }
        let b = mono[0];
        let mut set: HashMap<u32, bool> = HashMap::new();
        for j in 0..=a / 2 {
            if !odd(b as i64 - 1 - j as i64, a as i64 - 2 * j as i64) {
                continue;
            }
            for k in self.times(j, &mono[1..]) {
                let inner = self.basis[deg - (a + b - j) as usize][k as usize].clone();
                for l in self.times(a + b - j, &inner) {
                    *set.entry(l).or_insert(false) ^= true;
                }
            }
        }
        let mut r: Vec<u32> = set
            .into_iter()
            .filter_map(|(k, v)| v.then_some(k))
            .collect();
        r.sort_unstable();
        self.memo.insert(key, r.clone());
        r
    }
}

/// The excess of Sq^I: 0 for the empty monomial.
fn excess(m: &[u8]) -> usize {
    m.first().map_or(0, |&f| {
        2 * f as usize - m.iter().map(|&x| x as usize).sum::<usize>()
    })
}

#[derive(Clone)]
struct Gen {
    degree: usize,
    /// d(generator), as terms (generator of the module below, monomial index).
    boundary: Vec<(u32, u32)>,
}

/// The basis of a suspension Σ^shift of a free unstable module in one internal degree.
struct Layout {
    offset: Vec<usize>,
    /// for each generator, the position of each monomial index, or MAX if it is 0 there
    position: Vec<Vec<u32>>,
    elements: Vec<(u32, u32)>,
}

fn layout(alg: &Algebra, gens: &[Gen], t: usize, shift: usize) -> Layout {
    let mut l = Layout {
        offset: vec![],
        position: vec![],
        elements: vec![],
    };
    for (g, gen) in gens.iter().enumerate() {
        l.offset.push(l.elements.len());
        let mut pos = vec![];
        if gen.degree + shift <= t {
            let d = t - gen.degree - shift;
            for (k, m) in alg.basis[d].iter().enumerate() {
                if excess(m) <= gen.degree {
                    pos.push(l.elements.len() as u32);
                    l.elements.push((g as u32, k as u32));
                } else {
                    pos.push(u32::MAX);
                }
            }
        }
        l.position.push(pos);
    }
    l
}

/// Sq^I applied to a sum of terms.
/// `value` has terms (generator, monomial index) in internal degree t0 of Σ^shift of `gens`.
fn act(
    alg: &mut Algebra,
    gens: &[Gen],
    mono: &[u8],
    value: &[(u32, u32)],
    t0: usize,
    shift: usize,
) -> Vec<(u32, u32)> {
    let mut cur: Vec<(u32, u32)> = value.to_vec();
    let mut t = t0;
    for &a in mono.iter().rev() {
        let mut set: HashMap<(u32, u32), bool> = HashMap::new();
        for &(g, k) in &cur {
            let h = gens[g as usize].degree;
            let d = t - h - shift;
            let m = alg.basis[d][k as usize].clone();
            for l in alg.times(a, &m) {
                if excess(&alg.basis[d + a as usize][l as usize]) <= h {
                    *set.entry((g, l)).or_insert(false) ^= true;
                }
            }
        }
        t += a as usize;
        cur = set
            .into_iter()
            .filter_map(|(k, v)| v.then_some(k))
            .collect();
    }
    cur
}

fn to_bits(l: &Layout, terms: &[(u32, u32)]) -> Bits {
    let mut v = zero(l.elements.len());
    for &(g, k) in terms {
        let p = l.position[g as usize][k as usize];
        assert!(p != u32::MAX);
        flip(&mut v, p as usize);
    }
    v
}

/// The minimal resolution of Σ^sphere F_2 through internal degree `top` and filtration `fmax`.
struct Resolution {
    sphere: usize,
    gens: Vec<Vec<Gen>>,
}

fn resolve(alg: &mut Algebra, sphere: usize, top: usize, fmax: usize) -> Resolution {
    let mut res = Resolution {
        sphere,
        gens: vec![vec![]; fmax + 1],
    };
    res.gens[0].push(Gen {
        degree: sphere,
        boundary: vec![],
    });
    for t in sphere + 1..=top {
        // the kernel of d_0 (the augmentation) in degree t is all of P_0
        let l0 = layout(alg, &res.gens[0], t, 0);
        let mut kernel: Vec<Bits> = (0..l0.elements.len())
            .map(|i| {
                let mut v = zero(l0.elements.len());
                flip(&mut v, i);
                v
            })
            .collect();
        let mut below = l0;
        for f in 1..=fmax {
            let here = layout(alg, &res.gens[f], t, 0);
            let n = here.elements.len();
            let mut ech = Echelon::default();
            let mut next_kernel = vec![];
            for (i, &(g, k)) in here.elements.iter().enumerate() {
                let gen = res.gens[f][g as usize].clone();
                let mono = alg.basis[t - gen.degree][k as usize].clone();
                let image = act(alg, &res.gens[f - 1], &mono, &gen.boundary, gen.degree, 0);
                let mut tag = zero(n);
                flip(&mut tag, i);
                if let Err(tag) = ech.insert(to_bits(&below, &image), tag) {
                    next_kernel.push(tag);
                }
            }
            let mut new = vec![];
            for z in kernel {
                if ech.insert(z.clone(), zero(n)).is_ok() {
                    let boundary = ones(&z).map(|p| below.elements[p]).collect();
                    new.push(Gen {
                        degree: t,
                        boundary,
                    });
                }
            }
            res.gens[f].extend(new);
            // new generators come after the old basis, so the kernel vectors stay valid
            below = layout(alg, &res.gens[f], t, 0);
            kernel = next_kernel
                .into_iter()
                .map(|mut v: Bits| {
                    v.resize(below.elements.len().div_ceil(64), 0);
                    v
                })
                .collect();
        }
    }
    res
}

impl Resolution {
    /// The generators of filtration f in stem s: a basis of E_2.
    fn classes(&self, s: usize, f: usize) -> Vec<usize> {
        (0..self.gens[f].len())
            .filter(|&g| self.gens[f][g].degree == self.sphere + s + f)
            .collect()
    }
}

/// A chain map from `source` (filtration offset + i) to Σ^shift of `target` (filtration i):
/// values[i] has its value on each generator. On the generators of filtration `offset` it is
/// ι for those in `start` and 0 for the others.
struct Lift {
    values: Vec<HashMap<usize, Vec<(u32, u32)>>>,
}

#[allow(clippy::too_many_arguments)]
fn lift(
    alg: &mut Algebra,
    source: &Resolution,
    offset: usize,
    target: &Resolution,
    shift: usize,
    start: &[usize],
    levels: usize,
    top: usize,
) -> Lift {
    let base = target.sphere + shift;
    let mut values: Vec<HashMap<usize, Vec<(u32, u32)>>> = vec![HashMap::new(); levels + 1];
    for (g, gen) in source.gens[offset].iter().enumerate() {
        if gen.degree <= top {
            let v = if start.contains(&g) {
                assert_eq!(gen.degree, base);
                vec![(0, 0)]
            } else {
                vec![]
            };
            values[0].insert(g, v);
        }
    }
    for i in 1..=levels {
        let mut systems: HashMap<usize, (Layout, Layout, Echelon)> = HashMap::new();
        for (g, gen) in source.gens[offset + i].iter().enumerate() {
            let t = gen.degree;
            if t > top {
                continue;
            }
            // the image of the boundary under the level below
            let mut set: HashMap<(u32, u32), bool> = HashMap::new();
            for &(h, k) in &gen.boundary {
                let hd = source.gens[offset + i - 1][h as usize].degree;
                let mono = alg.basis[t - hd][k as usize].clone();
                let val = values[i - 1]
                    .get(&(h as usize))
                    .expect("value below")
                    .clone();
                for term in act(alg, &target.gens[i - 1], &mono, &val, hd, shift) {
                    *set.entry(term).or_insert(false) ^= true;
                }
            }
            let rhs: Vec<(u32, u32)> = set
                .into_iter()
                .filter_map(|(k, v)| v.then_some(k))
                .collect();
            if t < base {
                assert!(rhs.is_empty());
                values[i].insert(g, vec![]);
                continue;
            }
            let (here, below, ech) = systems.entry(t).or_insert_with(|| {
                let here = layout(alg, &target.gens[i], t, shift);
                let below = layout(alg, &target.gens[i - 1], t, shift);
                let mut ech = Echelon::default();
                for (j, &(h, k)) in here.elements.iter().enumerate() {
                    let tg = target.gens[i][h as usize].clone();
                    let mono = alg.basis[t - tg.degree - shift][k as usize].clone();
                    let image = act(
                        alg,
                        &target.gens[i - 1],
                        &mono,
                        &tg.boundary,
                        tg.degree + shift,
                        shift,
                    );
                    let mut tag = zero(here.elements.len());
                    flip(&mut tag, j);
                    let _ = ech.insert(to_bits(&below, &image), tag);
                }
                (here, below, ech)
            });
            let mut v = to_bits(below, &rhs);
            let mut tag = zero(here.elements.len());
            ech.reduce(&mut v, &mut tag);
            assert!(lead(&v).is_none(), "the lift does not exist");
            values[i].insert(g, ones(&tag).map(|p| here.elements[p]).collect());
        }
    }
    Lift { values }
}

mod claims;

fn main() {
    claims::run();
}
