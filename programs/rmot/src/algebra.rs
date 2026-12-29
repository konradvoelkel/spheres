//! The R-motivic Steenrod algebra on the admissible Sq^I, free over F_2[tau, rho]. In a fixed
//! bidegree the powers of tau and rho at each Sq^I are forced, so an element is a set of
//! admissible sequences. A sequence is named by its number in the list sorted by degree, then
//! lexicographically. The formulas are those of `scripts/tables/ext_motivic_r.py`.

use std::collections::HashMap;
use std::rc::Rc;

/// Whether the binomial coefficient is odd.
fn odd(n: i32, k: i32) -> bool {
    0 <= k && k <= n && n & k == k
}

/// Sq^a Sq^b for a < 2b as a sum of Sq^i Sq^j.
fn adem(a: i32, b: i32) -> Vec<(i32, i32)> {
    let mut out = vec![];
    for j in 0..=a / 2 {
        let c = odd(b - 1 - j, a - 2 * j);
        if a % 2 == 0 {
            if c {
                out.push((a + b - j, j));
                if b % 2 == 1 && j % 2 == 1 {
                    out.push((a + b - j - 1, j));
                }
            }
        } else if c && (j - b).rem_euclid(2) == 0 {
            out.push((a + b - j, j));
        } else if b % 2 == 0 && j % 2 == 1 && odd(b - 1 - j, a - 1 - 2 * j) {
            out.push((a + b - j - 1, j));
        }
    }
    out
}

/// Keeps the items that occur an odd number of times, sorted.
fn parity(mut v: Vec<u32>) -> Vec<u32> {
    v.sort_unstable();
    let mut out: Vec<u32> = Vec::with_capacity(v.len());
    for x in v {
        if out.last() == Some(&x) {
            out.pop();
        } else {
            out.push(x);
        }
    }
    out
}

pub struct Algebra {
    pub top: usize,
    pub seqs: Vec<Vec<u16>>,
    pub degree: Vec<usize>,
    pub weight: Vec<i32>,
    /// `end[d]` is the number of sequences of degree <= d.
    pub end: Vec<usize>,
    index: HashMap<Vec<u16>, u32>,
    past: HashMap<(i32, i32), Rc<Vec<i32>>>,
    memo: HashMap<(i32, u32), Rc<Vec<u32>>>,
}

fn admissible(top: usize, s: &mut Vec<u16>, d: usize, out: &mut Vec<Vec<u16>>) {
    out.push(s.clone());
    let first = s.first().map_or(1, |&k| 2 * k as usize);
    for k in first..=top - d {
        s.insert(0, k as u16);
        admissible(top, s, d + k, out);
        s.remove(0);
    }
}

fn degree_of(s: &[u16]) -> usize {
    s.iter().map(|&k| k as usize).sum()
}

impl Algebra {
    pub fn new(top: usize) -> Algebra {
        let mut seqs = vec![];
        admissible(top, &mut vec![], 0, &mut seqs);
        seqs.sort_by(|a, b| (degree_of(a), a).cmp(&(degree_of(b), b)));
        let degree: Vec<usize> = seqs.iter().map(|s| degree_of(s)).collect();
        let weight = seqs
            .iter()
            .map(|s| s.iter().map(|&k| i32::from(k / 2)).sum())
            .collect();
        let end = (0..=top)
            .map(|d| degree.partition_point(|&x| x <= d))
            .collect();
        let index = seqs
            .iter()
            .enumerate()
            .map(|(i, s)| (s.clone(), i as u32))
            .collect();
        Algebra {
            top,
            seqs,
            degree,
            weight,
            end,
            index,
            past: HashMap::new(),
            memo: HashMap::new(),
        }
    }

    fn number(&self, s: &[u16]) -> u32 {
        self.index[s]
    }

    /// The sequence without its first letter.
    pub fn rest(&self, s: u32) -> u32 {
        self.number(&self.seqs[s as usize][1..])
    }

    /// The j with Sq^k tau^a = sum of (tau, rho)-monomials times Sq^j.
    pub fn past_tau(&mut self, k: i32, a: i32) -> Rc<Vec<i32>> {
        assert!(a >= 0, "a negative power of tau");
        if let Some(r) = self.past.get(&(k, a)) {
            return r.clone();
        }
        let out = if a == 0 {
            vec![k]
        } else {
            let mut set = std::collections::BTreeSet::new();
            for j in (k - if k % 2 == 0 { 1 } else { 2 }..=k)
                .rev()
                .filter(|&j| j >= 0)
            {
                for &q in self.past_tau(j, a - 1).iter() {
                    if !set.remove(&q) {
                        set.insert(q);
                    }
                }
            }
            set.into_iter().collect()
        };
        let out = Rc::new(out);
        self.past.insert((k, a), out.clone());
        out
    }

    /// The exponent of tau at Sq^s in an element of the bidegree (p, w).
    pub fn tau_power(&self, p: i32, w: i32, s: u32) -> i32 {
        w - (p - self.degree[s as usize] as i32) - self.weight[s as usize]
    }

    /// Sq^k Sq^s in the admissible basis.
    pub fn times(&mut self, k: i32, s: u32) -> Rc<Vec<u32>> {
        if let Some(r) = self.memo.get(&(k, s)) {
            return r.clone();
        }
        let seq = &self.seqs[s as usize];
        let out = if k == 0 {
            vec![s]
        } else if seq.first().is_none_or(|&f| k >= 2 * i32::from(f)) {
            let mut t = vec![k as u16];
            t.extend_from_slice(seq);
            vec![self.number(&t)]
        } else {
            let first = i32::from(seq[0]);
            let rest = self.rest(s);
            let mut sum = vec![];
            for (i, j) in adem(k, first) {
                for &y in self.times(j, rest).iter() {
                    let p = j + self.degree[rest as usize] as i32;
                    let w = j / 2 + self.weight[rest as usize];
                    let e = self.tau_power(p, w, y);
                    for &q in self.past_tau(i, e).iter() {
                        sum.extend_from_slice(&self.times(q, y));
                    }
                }
            }
            parity(sum)
        };
        let out = Rc::new(out);
        self.memo.insert((k, s), out.clone());
        out
    }

    /// Whether Sq^s acts on tau^n in F_2[tau, rho] not as zero.
    pub fn on_tau(&mut self, s: u32, mut n: i32) -> bool {
        for i in (0..self.seqs[s as usize].len()).rev() {
            let k = i32::from(self.seqs[s as usize][i]);
            if !self.past_tau(k, n).contains(&0) {
                return false;
            }
            n += k / 2 - k;
        }
        true
    }
}
