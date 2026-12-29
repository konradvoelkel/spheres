//! The mod 2 Steenrod algebra in the Milnor basis, to a given degree.
//!
//! The basis of each degree is sorted by excess (the sum of the exponents).
//! The free unstable module F(m) is the quotient of A by the elements of
//! excess > m, which are spanned by Milnor basis elements (Kraines). So the
//! basis of F(m) in degree k is an initial piece of the basis of A.

use std::collections::HashMap;

use crate::parallel::parallel_map;

const LEN: usize = 6; // degree < 2^7 - 1

type Exponents = [u8; LEN];

pub struct Algebra {
    /// `up_to[k][m]`: how many basis elements of degree k have excess <= m.
    up_to: Vec<Vec<usize>>,
    words: Vec<usize>,
    /// `products[a][b]`: for each pair of basis elements a bit vector.
    products: Vec<Vec<Vec<u64>>>,
}

fn basis(degree: usize) -> Vec<Exponents> {
    fn fill(at: usize, rest: usize, now: &mut Exponents, out: &mut Vec<Exponents>) {
        if at == 0 {
            now[0] = rest as u8;
            out.push(*now);
            return;
        }
        let size = (2 << at) - 1;
        for e in 0..=rest / size {
            now[at] = e as u8;
            fill(at - 1, rest - e * size, now, out);
        }
        now[at] = 0;
    }
    let mut out = Vec::new();
    fill(LEN - 1, degree, &mut [0; LEN], &mut out);
    out.sort_by_key(|r| (excess(r), *r));
    out
}

fn excess(r: &Exponents) -> usize {
    r.iter().map(|&e| e as usize).sum()
}

/// Milnor's product formula: calls `found` for every matrix whose
/// multinomial coefficients are all odd.
struct Product<'a> {
    /// What is left of the exponents of the right factor.
    s: [u8; LEN],
    /// The sums over the diagonals so far.
    t: [u8; LEN + 1],
    r: &'a Exponents,
}

impl Product<'_> {
    /// Choose row i, columns j, j-1, ..., 1; `rest` is what row i has left.
    fn choose(&mut self, i: usize, j: usize, rest: u8, found: &mut impl FnMut(&Exponents)) {
        if j == 0 {
            // column 0 takes the rest of the row, on the diagonal i
            if self.t[i] & rest != 0 {
                return;
            }
            self.t[i] += rest;
            if i == 0 {
                self.top_row(found);
            } else {
                self.choose(i - 1, LEN, self.r[i - 1], found);
            }
            self.t[i] -= rest;
            return;
        }
        let most = if j >= 8 { 0 } else { rest >> j }.min(self.s[j - 1]);
        for x in 0..=most {
            // entry (i + 1, j) lies on the diagonal i + 1 + j
            let diagonal = i + j;
            if x > 0 && (diagonal >= LEN || self.t[diagonal] & x != 0) {
                continue;
            }
            self.s[j - 1] -= x;
            if x > 0 {
                self.t[diagonal] += x;
            }
            self.choose(i, j - 1, rest - (x << j), found);
            if x > 0 {
                self.t[diagonal] -= x;
            }
            self.s[j - 1] += x;
        }
    }

    /// Row 0 takes what the columns have left.
    fn top_row(&self, found: &mut impl FnMut(&Exponents)) {
        let mut out = [0; LEN];
        for (j, o) in out.iter_mut().enumerate() {
            if self.t[j] & self.s[j] != 0 {
                return;
            }
            *o = self.t[j] + self.s[j];
        }
        found(&out);
    }
}

fn multiply(r: &Exponents, s: &Exponents, mut found: impl FnMut(&Exponents)) {
    let mut p = Product {
        s: *s,
        t: [0; LEN + 1],
        r,
    };
    p.choose(LEN - 1, LEN, r[LEN - 1], &mut found);
}

impl Algebra {
    pub fn new(top: usize, threads: usize) -> Self {
        assert!(top < (2 << LEN) - 1, "degree too large");
        let bases: Vec<_> = (0..=top).map(basis).collect();
        let up_to = bases
            .iter()
            .enumerate()
            .map(|(k, b)| {
                (0..=k)
                    .map(|m| b.partition_point(|r| excess(r) <= m))
                    .collect()
            })
            .collect();
        let words: Vec<usize> = bases.iter().map(|b| b.len().div_ceil(64)).collect();
        let index: Vec<HashMap<Exponents, usize>> = bases
            .iter()
            .map(|b| b.iter().enumerate().map(|(i, r)| (*r, i)).collect())
            .collect();
        let pairs: Vec<(usize, usize)> = (0..=top)
            .flat_map(|a| (0..=top - a).map(move |b| (a, b)))
            .collect();
        let tables = parallel_map(threads, &pairs, |&(a, b)| {
            let w = words[a + b];
            let mut table = vec![0u64; bases[a].len() * bases[b].len() * w];
            for (r, out) in bases[a].iter().zip(table.chunks_mut(w * bases[b].len())) {
                for (s, out) in bases[b].iter().zip(out.chunks_mut(w)) {
                    multiply(r, s, |t| {
                        let i = index[a + b][t];
                        out[i / 64] ^= 1 << (i % 64);
                    });
                }
            }
            table
        });
        let mut products: Vec<Vec<Vec<u64>>> = vec![Vec::new(); top + 1];
        for (&(a, _), table) in pairs.iter().zip(tables) {
            products[a].push(table);
        }
        Self {
            up_to,
            words,
            products,
        }
    }

    /// The dimension of F(m) in degree m + k.
    pub fn dimension(&self, k: usize, m: usize) -> usize {
        self.up_to[k][m.min(k)]
    }

    /// The product of element i of degree a and element j of degree b.
    #[inline]
    pub fn product(&self, a: usize, i: usize, b: usize, j: usize) -> &[u64] {
        let w = self.words[a + b];
        let at = (i * self.up_to[b][b] + j) * w;
        &self.products[a][b][at..at + w]
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn single(alg: &Algebra, k: usize) -> usize {
        alg.dimension(k, k) - 1 // Sq(k) alone has the largest excess
    }

    #[test]
    fn adem_relations() {
        let alg = Algebra::new(12, 1);
        let sq = |a: usize, b: usize| alg.product(a, single(&alg, a), b, single(&alg, b)).to_vec();
        assert_eq!(sq(1, 1), [0]);
        // Sq^2 Sq^2 = Sq^3 Sq^1
        assert_eq!(sq(2, 2), sq(3, 1));
        // Sq^2 Sq^4 = Sq^6 + Sq^5 Sq^1
        let sum: Vec<u64> = sq(0, 6).iter().zip(sq(5, 1)).map(|(a, b)| a ^ b).collect();
        assert_eq!(sq(2, 4), sum);
    }

    #[test]
    fn associative() {
        let top = 18;
        let alg = Algebra::new(top, 2);
        let times = |a: usize, i: usize, b: usize, v: &[u64]| {
            let mut out = vec![0; alg.words[a + b]];
            for j in (0..alg.dimension(b, b)).filter(|j| v[j / 64] >> (j % 64) & 1 == 1) {
                for (o, x) in out.iter_mut().zip(alg.product(a, i, b, j)) {
                    *o ^= x;
                }
            }
            out
        };
        for a in 0..=top {
            for b in 0..=top - a {
                let c = top - a - b;
                for i in 0..alg.dimension(a, a) {
                    for j in 0..alg.dimension(b, b) {
                        for k in 0..alg.dimension(c, c) {
                            let right = times(a, i, b + c, alg.product(b, j, c, k));
                            let mut left = vec![0; alg.words[top]];
                            let ab = alg.product(a, i, b, j);
                            for l in (0..alg.dimension(a + b, a + b))
                                .filter(|l| ab[l / 64] >> (l % 64) & 1 == 1)
                            {
                                for (o, x) in left.iter_mut().zip(alg.product(a + b, l, c, k)) {
                                    *o ^= x;
                                }
                            }
                            assert_eq!(left, right);
                        }
                    }
                }
            }
        }
    }
}
