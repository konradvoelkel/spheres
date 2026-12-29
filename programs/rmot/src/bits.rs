//! Vectors over F_2 as words, without leading zero words, and echelon forms keyed by the highest bit.

#[derive(Clone, Default, PartialEq, Eq, Debug)]
pub struct Bits(Vec<u64>);

impl Bits {
    pub fn unit(i: usize) -> Bits {
        let mut v = Bits::default();
        v.flip(i);
        v
    }
    pub fn flip(&mut self, i: usize) {
        if self.0.len() <= i / 64 {
            self.0.resize(i / 64 + 1, 0);
        }
        self.0[i / 64] ^= 1 << (i % 64);
        self.trim();
    }
    pub fn add(&mut self, other: &Bits) {
        if self.0.len() < other.0.len() {
            self.0.resize(other.0.len(), 0);
        }
        for (a, b) in self.0.iter_mut().zip(&other.0) {
            *a ^= b;
        }
        self.trim();
    }
    fn trim(&mut self) {
        while self.0.last() == Some(&0) {
            self.0.pop();
        }
    }
    /// The highest bit.
    pub fn lead(&self) -> Option<usize> {
        self.0
            .last()
            .map(|w| 64 * self.0.len() - 1 - w.leading_zeros() as usize)
    }
    pub fn is_zero(&self) -> bool {
        self.0.is_empty()
    }
    /// The set bits, ascending.
    pub fn ones(&self) -> impl Iterator<Item = usize> + '_ {
        self.0.iter().enumerate().flat_map(|(k, &w)| {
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
    pub fn has(&self, i: usize) -> bool {
        self.0.get(i / 64).is_some_and(|w| w >> (i % 64) & 1 == 1)
    }
}

/// A subspace in echelon form: the highest bits of its vectors differ.
#[derive(Default)]
pub struct Reduced {
    table: std::collections::HashMap<usize, Bits>,
}

impl Reduced {
    pub fn new<'a>(vectors: impl IntoIterator<Item = &'a Bits>) -> Reduced {
        let mut r = Reduced::default();
        for v in vectors {
            r.insert(v);
        }
        r
    }
    /// The representative of v modulo the subspace with no bit at a highest bit of it.
    pub fn rest(&self, v: &Bits) -> Bits {
        let mut v = v.clone();
        let mut out = Bits::default();
        while let Some(l) = v.lead() {
            if let Some(hit) = self.table.get(&l) {
                v.add(hit);
            } else {
                v.flip(l);
                out.flip(l);
            }
        }
        out
    }
    /// Adds v; false if it was in the subspace.
    pub fn insert(&mut self, v: &Bits) -> bool {
        let rest = self.rest(v);
        let Some(l) = rest.lead() else { return false };
        self.table.insert(l, rest);
        true
    }
}

/// An echelon form that remembers, for each row, the combination of inputs that gave it.
#[derive(Default)]
pub struct Tracked {
    table: std::collections::HashMap<usize, (Bits, Bits)>,
}

impl Tracked {
    /// Reduces (v, track) until the highest bit of v is new, or v is 0.
    pub fn reduce(&self, v: &mut Bits, track: &mut Bits) {
        while let Some(l) = v.lead() {
            let Some((x, t)) = self.table.get(&l) else {
                break;
            };
            v.add(x);
            track.add(t);
        }
    }
    pub fn put(&mut self, v: Bits, track: Bits) {
        let l = v.lead().expect("a row is not 0");
        self.table.insert(l, (v, track));
    }
    pub fn get(&self, l: usize) -> Option<&(Bits, Bits)> {
        self.table.get(&l)
    }
}
