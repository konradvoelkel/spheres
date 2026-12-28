//! Linear algebra over the field with two elements.

#[derive(Clone)]
pub struct Matrix {
    pub rows: usize,
    pub columns: usize,
    words: usize,
    bits: Vec<u64>,
}

/// The positions of the ones of a bit vector.
pub fn ones(row: &[u64]) -> impl Iterator<Item = usize> + '_ {
    row.iter().enumerate().flat_map(|(w, &word)| {
        std::iter::successors((word != 0).then_some(word), |&x| {
            let y = x & (x - 1);
            (y != 0).then_some(y)
        })
        .map(move |x| w * 64 + x.trailing_zeros() as usize)
    })
}

#[inline]
fn add(to: &mut [u64], from: &[u64]) {
    for (a, b) in to.iter_mut().zip(from) {
        *a ^= b;
    }
}

/// Adds the first `count` bits of `from` to `to`, starting at bit `at`.
#[inline]
pub fn add_at(to: &mut [u64], at: usize, from: &[u64], count: usize) {
    let (word, shift) = (at / 64, at % 64);
    for (i, &x) in from.iter().enumerate().take(count.div_ceil(64)) {
        let left = count - 64 * i;
        let x = if left < 64 { x & ((1 << left) - 1) } else { x };
        to[word + i] ^= x << shift;
        if shift > 0 {
            let carry = x >> (64 - shift);
            if carry != 0 {
                to[word + i + 1] ^= carry;
            }
        }
    }
}

impl Matrix {
    pub fn new(rows: usize, columns: usize) -> Self {
        let words = columns.div_ceil(64);
        Self {
            rows,
            columns,
            words,
            bits: vec![0; rows * words],
        }
    }

    pub fn words(&self) -> usize {
        self.words
    }

    pub fn row(&self, i: usize) -> &[u64] {
        &self.bits[i * self.words..(i + 1) * self.words]
    }

    pub fn row_mut(&mut self, i: usize) -> &mut [u64] {
        &mut self.bits[i * self.words..(i + 1) * self.words]
    }

    pub fn flip(&mut self, i: usize, j: usize) {
        self.row_mut(i)[j / 64] ^= 1 << (j % 64);
    }

    pub fn get(&self, i: usize, j: usize) -> bool {
        self.row(i)[j / 64] >> (j % 64) & 1 == 1
    }

    fn add_row(&mut self, to: usize, from: usize) {
        let w = self.words;
        if to < from {
            let (a, b) = self.bits.split_at_mut(from * w);
            add(&mut a[to * w..(to + 1) * w], &b[..w]);
        } else {
            let (a, b) = self.bits.split_at_mut(to * w);
            add(&mut b[..w], &a[from * w..(from + 1) * w]);
        }
    }

    pub fn echelon(self) -> Echelon {
        let mut out = Echelon {
            pivot: vec![None; self.columns],
            rows: Vec::new(),
        };
        for i in 0..self.rows {
            out.insert(self.row(i).to_vec());
        }
        out
    }

    /// Solves x · self = b for every row b of `right`, and finds a basis of
    /// the kernel, the x with x · self = 0. `None` for an unsolvable b.
    pub fn solve(&self, right: &[Vec<u64>]) -> (Vec<Vec<u64>>, Vec<Option<Vec<u64>>>) {
        // the transposed matrix, with the right sides as further columns
        let mut m = Matrix::new(self.columns, self.rows + right.len());
        let sides = (0..self.rows)
            .map(|i| self.row(i))
            .chain(right.iter().map(Vec::as_slice));
        for (i, row) in sides.enumerate() {
            for j in ones(row) {
                m.flip(j, i);
            }
        }
        let pivots = m.reduce(self.rows);
        let vector = |column: usize| {
            let mut x = vec![0u64; self.rows.div_ceil(64)];
            for (i, &p) in pivots.iter().enumerate() {
                if m.get(i, column) {
                    x[p / 64] |= 1 << (p % 64);
                }
            }
            x
        };
        let mut is_pivot = vec![false; self.rows];
        pivots.iter().for_each(|&p| is_pivot[p] = true);
        let kernel = (0..self.rows)
            .filter(|&c| !is_pivot[c])
            .map(|c| {
                let mut x = vector(c);
                x[c / 64] |= 1 << (c % 64);
                x
            })
            .collect();
        let solutions = (self.rows..self.rows + right.len())
            .map(|c| {
                (pivots.len()..m.rows)
                    .all(|i| !m.get(i, c))
                    .then(|| vector(c))
            })
            .collect();
        (kernel, solutions)
    }
}

impl Matrix {
    /// A matrix Q with b · Q · self = b for every b in the span of the rows.
    pub fn quasi_inverse(&self) -> Matrix {
        // the transposed matrix, with the unit matrix as further columns
        let mut m = Matrix::new(self.columns, self.rows + self.columns);
        for i in 0..self.rows {
            for j in ones(self.row(i)) {
                m.flip(j, i);
            }
        }
        for j in 0..self.columns {
            m.flip(j, self.rows + j);
        }
        let pivots = m.reduce(self.rows);
        let mut out = Matrix::new(self.columns, self.rows);
        for (i, &p) in pivots.iter().enumerate() {
            for c in ones(m.row(i)).filter(|&c| c >= self.rows) {
                out.flip(c - self.rows, p);
            }
        }
        out
    }

    /// Row reduction in the first `columns` columns; the pivot of each row.
    fn reduce(&mut self, columns: usize) -> Vec<usize> {
        let mut pivots = Vec::new();
        for column in 0..columns {
            let at = pivots.len();
            let Some(found) = (at..self.rows).find(|&i| self.get(i, column)) else {
                continue;
            };
            if found != at {
                self.add_row(at, found);
            }
            for i in 0..self.rows {
                if i != at && self.get(i, column) {
                    self.add_row(i, at);
                }
            }
            pivots.push(column);
        }
        pivots
    }

    /// The product of a row vector with the matrix.
    pub fn times(&self, x: &[u64]) -> Vec<u64> {
        let mut out = vec![0; self.words];
        ones(x).for_each(|i| add(&mut out, self.row(i)));
        out
    }
}

/// Rows with different leading ones.
#[derive(Clone)]
pub struct Echelon {
    pivot: Vec<Option<usize>>,
    rows: Vec<Vec<u64>>,
}

impl Echelon {
    pub fn rows(&self) -> &[Vec<u64>] {
        &self.rows
    }

    pub fn rank(&self) -> usize {
        self.rows.len()
    }

    /// Adds a row; false if it was already in the span.
    pub fn insert(&mut self, mut row: Vec<u64>) -> bool {
        for w in 0..row.len() {
            while row[w] != 0 {
                let column = w * 64 + row[w].trailing_zeros() as usize;
                match self.pivot[column] {
                    Some(i) => add(&mut row[w..], &self.rows[i][w..]),
                    None => {
                        self.pivot[column] = Some(self.rows.len());
                        self.rows.push(row);
                        return true;
                    }
                }
            }
        }
        false
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn solve_and_rank() {
        // a fixed pseudorandom matrix of low rank
        let (rows, columns) = (90, 130);
        let mut x = 12345u64;
        let mut m = Matrix::new(rows, columns);
        for i in 0..40 {
            for j in 0..columns {
                x = x
                    .wrapping_mul(6364136223846793005)
                    .wrapping_add(1442695040888963407);
                if x >> 63 == 1 {
                    m.flip(i, j);
                }
            }
        }
        for i in 40..rows {
            m.add_row(i, i - 40);
            m.add_row(i, i - 23);
        }
        let apply = |v: &[u64]| {
            let mut out = vec![0; columns.div_ceil(64)];
            ones(v).for_each(|i| add(&mut out, m.row(i)));
            out
        };
        let outside = {
            let mut e = m.clone().echelon();
            let unit = |j: usize| {
                let mut u = vec![0; columns.div_ceil(64)];
                u[j / 64] = 1 << (j % 64);
                u
            };
            (0..columns)
                .map(unit)
                .find(|u| e.insert(u.clone()))
                .unwrap()
        };
        let (kernel, solutions) = m.solve(&[m.row(77).to_vec(), outside]);
        assert_eq!(kernel.len() + m.clone().echelon().rank(), rows);
        assert!(kernel.iter().all(|k| apply(k).iter().all(|&w| w == 0)));
        assert_eq!(apply(solutions[0].as_ref().unwrap()), m.row(77));
        let q = m.quasi_inverse();
        assert!((0..rows).all(|i| m.times(&q.times(m.row(i))) == m.row(i)));
        assert!(solutions[1].is_none());
    }

    #[test]
    fn shifted_addition() {
        let from = [!0u64, !0];
        let mut to = [0u64; 4];
        add_at(&mut to, 60, &from, 70);
        assert_eq!(ones(&to).collect::<Vec<_>>(), (60..130).collect::<Vec<_>>());
    }
}
