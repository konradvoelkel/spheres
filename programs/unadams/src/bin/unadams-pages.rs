//! Differentials of the unstable Adams spectral sequences at 2 of all
//! spheres, from stable ones, by naturality and the Leibniz rule for
//! compositions. It reads the tables that `unadams` writes.
//!
//! For every class x of E2 of a place, not only for a basis:
//!   life   x survives to E_life
//!   end    x does not survive to E_(end + 1)
//!   cell r if x survives to E_r, every y in E2 that represents d_r(x) lies in it
//! and for every y of E2 `hit`: y lies in B_hit, what d_2, ..., d_(hit-1) hit.
//!
//! What is not known is a set that is too large, never a zero. Each rule only
//! makes a set smaller, a life longer, an end or a hit earlier. The rules are
//! in the README; a result that contradicts another one is reported.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::Write as _;
use std::path::Path;
use std::time::Instant;
use std::{env, fs, process};

const NEVER: u8 = 99;
const WIDE: usize = 8;
const LAST: usize = 8; // the last page whose differentials are studied

type Set = [u64; 4];
const EMPTY: Set = [0; 4];

fn single(v: usize) -> Set {
    let mut s = EMPTY;
    s[v >> 6] = 1 << (v & 63);
    s
}
fn has(s: &Set, v: usize) -> bool {
    s[v >> 6] >> (v & 63) & 1 == 1
}
fn put(s: &mut Set, v: usize) {
    s[v >> 6] |= 1 << (v & 63);
}
fn members(s: &Set) -> impl Iterator<Item = usize> + '_ {
    s.iter().enumerate().flat_map(|(w, &x)| {
        std::iter::successors((x != 0).then_some(x), |&x| {
            let y = x & (x - 1);
            (y != 0).then_some(y)
        })
        .map(move |x| w * 64 + x.trailing_zeros() as usize)
    })
}
fn count(s: &Set) -> u32 {
    s.iter().map(|x| x.count_ones()).sum()
}
fn and(a: &Set, b: &Set) -> Set {
    std::array::from_fn(|i| a[i] & b[i])
}
fn or(a: &Set, b: &Set) -> Set {
    std::array::from_fn(|i| a[i] | b[i])
}
fn is_empty(s: &Set) -> bool {
    s.iter().all(|&x| x == 0)
}
fn within(a: &Set, b: &Set) -> bool {
    (0..4).all(|i| a[i] & !b[i] == 0)
}
fn full(d: usize) -> Set {
    let mut s = EMPTY;
    (0..1usize << d).for_each(|v| put(&mut s, v));
    s
}
fn sum(a: &Set, b: &Set) -> Set {
    let (a, b) = if count(a) < count(b) { (b, a) } else { (a, b) };
    let mut out = EMPTY;
    for v in members(b) {
        members(a).for_each(|w| put(&mut out, v ^ w));
    }
    out
}
fn image(map: &[u16], s: &Set) -> Set {
    let mut out = EMPTY;
    members(s).for_each(|v| put(&mut out, map[v] as usize));
    out
}

/// The product of two vectors, by the table for pairs of basis elements.
fn multiply(table: Option<(usize, &[u16])>, a: usize, b: usize) -> usize {
    let Some((width, t)) = table else { return 0 };
    let mut out = 0;
    for i in (0..WIDE).filter(|i| a >> i & 1 == 1) {
        for j in (0..width).filter(|j| b >> j & 1 == 1) {
            out ^= t[i * width + j];
        }
    }
    out as usize
}

#[derive(Clone, Copy)]
struct Class {
    life: u8,
    end: u8,
    hit: u8,
    cells: [Set; LAST + 1],
}

struct Place {
    n: usize,
    s: usize,
    f: usize,
    dim: usize,
    /// The target of d_r: None beyond the range, or too wide.
    to: [Option<usize>; LAST + 1],
    from: [Option<usize>; LAST + 1],
    /// Whether the source of the d_r that ends here is known.
    source_known: [bool; LAST + 1],
    classes: Vec<Class>,
    high: [Set; LAST + 2],
}

/// A map of spectral sequences between two places, by the image of each vector.
struct Map {
    a: usize,
    b: usize,
    table: Vec<u16>,
    kind: usize,
}

/// Compositions: classes of `x` with classes y' of `y`, a sphere lower.
struct Pair {
    x: usize,
    y: usize,
    ey: usize,
}

/// By the places of x and y; within them by i * dim(y) + j for x_i y_j.
type Table = HashMap<(usize, usize), Box<[u16]>>;
type Key = (usize, usize, usize);

struct Engine {
    top: usize,
    places: Vec<Place>,
    /// By sphere (0 for S/2), stem and filtration.
    index: HashMap<Key, usize>,
    maps: Vec<Map>,
    out_of: Vec<Vec<usize>>,
    into: Vec<Vec<usize>>,
    /// The map of d-targets: for map m and page r the map between the targets.
    along: HashMap<(usize, usize, usize), usize>,
    products: Table,
    pairs: Vec<Pair>,
    pairs_at: Vec<Vec<usize>>,
    suspend: HashMap<usize, usize>,
    dirty: BTreeSet<usize>,
    dirty_pairs: BTreeSet<usize>,
    disputes: Vec<String>,
    counts: BTreeMap<&'static str, usize>,
    rule: &'static str,
    now: usize,
}

impl Place {
    fn new(
        (n, s, f): Key,
        dim: usize,
        to: [Option<usize>; LAST + 1],
        from: [Option<usize>; LAST + 1],
        source_known: [bool; LAST + 1],
        mut classes: Vec<Class>,
    ) -> Self {
        classes[0].life = NEVER;
        classes[0].hit = 0;
        let high = std::array::from_fn(|r| if r <= 2 { single(0) } else { full(dim) });
        Self {
            n,
            s,
            f,
            dim,
            to,
            from,
            source_known,
            classes,
            high,
        }
    }
}

impl Engine {
    fn new(top: usize, places: Vec<Place>, index: HashMap<Key, usize>, maps: Vec<Map>) -> Self {
        let count = places.len();
        let mut out = Self {
            top,
            places,
            index,
            maps,
            out_of: vec![Vec::new(); count],
            into: vec![Vec::new(); count],
            along: HashMap::new(),
            products: Table::new(),
            pairs: Vec::new(),
            pairs_at: vec![Vec::new(); count],
            suspend: HashMap::new(),
            dirty: (0..count - 1).collect(),
            dirty_pairs: BTreeSet::new(),
            disputes: Vec::new(),
            counts: BTreeMap::new(),
            rule: "",
            now: 0,
        };
        for (i, m) in out.maps.iter().enumerate() {
            out.out_of[m.a].push(i);
            out.into[m.b].push(i);
            out.along.insert((m.a, m.b, m.kind), i);
            if m.kind == 0 {
                out.suspend.insert(m.a, i);
            }
        }
        out
    }

    fn changed(&mut self, k: usize) {
        *self.counts.entry(self.rule).or_default() += 1;
        let near = |e: &Engine, k: usize| -> Vec<usize> {
            let mut out = vec![k];
            out.extend(e.out_of[k].iter().map(|&m| e.maps[m].b));
            out.extend(e.into[k].iter().map(|&m| e.maps[m].a));
            out
        };
        let mut all = vec![k];
        let p = &self.places[k];
        all.extend(p.to.iter().chain(&p.from).flatten());
        for q in all {
            let more = near(self, q);
            self.dirty.extend(more);
        }
        let pairs = self.pairs_at[k].clone();
        self.dirty_pairs.extend(pairs);
    }

    fn dispute(&mut self, k: usize, x: usize, text: &str) {
        let p = &self.places[k];
        if self.disputes.len() < 40 {
            let at = &self.places[self.now];
            self.disputes.push(format!(
                "S{} ({},{}) x={x:b}: {text}, rule {} at S{} ({},{})",
                p.n, p.s, p.f, self.rule, at.n, at.s, at.f
            ));
        }
    }

    fn set_life(&mut self, k: usize, x: usize, page: u8) {
        if x == 0 {
            return;
        }
        let c = &mut self.places[k].classes[x];
        if page <= c.life {
            return;
        }
        if page > c.end {
            let text = format!("survives to {page}, yet gone after {}", c.end);
            return self.dispute(k, x, &text);
        }
        c.life = page;
        self.changed(k);
    }

    fn set_end(&mut self, k: usize, x: usize, page: u8) {
        let c = &self.places[k].classes[x];
        if page >= c.end {
            return;
        }
        if x == 0 || page < c.life {
            let text = format!("gone after {page}, yet survives to {}", c.life);
            return self.dispute(k, x, &text);
        }
        self.places[k].classes[x].end = page;
        self.changed(k);
    }

    fn set_hit(&mut self, k: usize, y: usize, page: u8) {
        if y == 0 || page >= self.places[k].classes[y].hit {
            return;
        }
        self.places[k].classes[y].hit = page;
        self.changed(k);
        self.set_life(k, y, NEVER);
    }

    fn set_cell(&mut self, k: usize, x: usize, r: usize, by: &Set) {
        if x == 0 {
            return;
        }
        let c = &mut self.places[k].classes[x];
        let new = and(&c.cells[r], by);
        if new == c.cells[r] || (c.end as usize) < r {
            return;
        }
        c.cells[r] = new;
        if is_empty(&new) {
            self.set_end(k, x, r as u8 - 1);
        } else {
            self.changed(k);
        }
    }

    /// The possible representatives of d_r(x), if x survives to E_r.
    fn cell(&self, k: usize, x: usize, r: usize) -> Set {
        let p = &self.places[k];
        let c = &p.classes[x];
        if x == 0 || (c.life as usize) > r {
            return p.to[r].map_or(EMPTY, |t| self.places[t].high[r]);
        }
        c.cells[r]
    }

    fn low(&self, k: usize, r: usize) -> Set {
        let mut out = single(0);
        for (y, c) in self.places[k].classes.iter().enumerate() {
            if c.hit as usize <= r {
                put(&mut out, y);
            }
        }
        out
    }

    /// What d_2, ..., d_(r-1) may hit.
    fn raise(&mut self, k: usize) {
        let mut high = [EMPTY; LAST + 2];
        let p = &self.places[k];
        high[..=2].fill(single(0));
        for r in 2..=LAST {
            let mut now = high[r];
            if !p.source_known[r] {
                now = full(p.dim);
            } else if let Some(a) = p.from[r] {
                for x in 1..self.places[a].classes.len() {
                    if self.places[a].classes[x].end as usize >= r {
                        now = or(&now, &self.cell(a, x, r));
                    }
                }
            }
            // what is hit is a permanent cycle; and goes to what may be hit
            let mut kept = EMPTY;
            for y in members(&now) {
                if p.classes[y].end == NEVER
                    && self.out_of[k].iter().all(|&m| {
                        let m = &self.maps[m];
                        has(&self.places[m.b].high[r + 1], m.table[y] as usize)
                    })
                {
                    put(&mut kept, y);
                }
            }
            high[r + 1] = and(&kept, &p.high[r + 1]);
        }
        if high != p.high {
            self.places[k].high = high;
            self.rule = "page";
            self.changed(k);
        }
    }

    fn study(&mut self, k: usize) {
        self.now = k;
        self.raise(k);
        let size = self.places[k].classes.len();
        // what is hit
        self.rule = "span";
        for r in 3..=LAST + 1 {
            let low = self.low(k, r);
            for a in members(&low) {
                for b in members(&low) {
                    self.set_hit(k, a ^ b, r as u8);
                }
            }
        }
        // d_r(x) from life and cells
        for r in 2..=LAST {
            let Some(t) = self.places[k].to[r] else { break };
            let (low, high) = (self.low(t, r), self.places[t].high[r]);
            for x in 1..size {
                let c = self.places[k].classes[x];
                if (c.end as usize) < r {
                    continue;
                }
                if (c.life as usize) <= r {
                    self.rule = "coset";
                    // x survives to E_r and not beyond: d_r(x) is not 0
                    let not_zero = c.life as usize == r && c.end as usize == r;
                    let mut kept = EMPTY;
                    for v in members(&c.cells[r]) {
                        if self.places[t].classes[v].end == NEVER
                            && !(not_zero && has(&low, v))
                            && members(&low).all(|b| has(&c.cells[r], v ^ b))
                        {
                            put(&mut kept, v);
                        }
                    }
                    self.set_cell(k, x, r, &kept);
                }
                let c = self.places[k].classes[x];
                if c.life as usize == r {
                    self.rule = "page";
                    if within(&c.cells[r], &low) {
                        self.set_life(k, x, r as u8 + 1);
                    } else if is_empty(&and(&c.cells[r], &high)) {
                        self.set_end(k, x, r as u8);
                    }
                    // one coset only: it is hit
                    let v = members(&c.cells[r]).next();
                    if let Some(v) = v
                        && count(&c.cells[r]) == count(&low)
                    {
                        self.rule = "hit";
                        debug_assert!(within(&c.cells[r], &sum(&single(v), &low)));
                        self.set_hit(t, v, r as u8 + 1);
                    }
                }
            }
            // sums
            self.rule = "sum";
            for x in 1..size {
                if (self.places[k].classes[x].life as usize) < r {
                    continue;
                }
                let cx = self.cell(k, x, r);
                for u in 1..size {
                    if u == x || (self.places[k].classes[u].end as usize) < r {
                        continue;
                    }
                    let e = self.places[k].classes[u ^ x].end;
                    if (e as usize) < r {
                        self.set_end(k, u, e);
                        continue;
                    }
                    if self.places[k].classes[u].life as usize > r {
                        continue;
                    }
                    let by = sum(&cx, &self.cell(k, u ^ x, r));
                    self.set_cell(k, u, r, &by);
                }
            }
        }
        self.rule = "sum";
        for x in 1..size {
            for u in 1..size {
                let l = self.places[k].classes[x]
                    .life
                    .min(self.places[k].classes[u].life);
                self.set_life(k, x ^ u, l);
            }
        }
        for m in self.out_of[k].clone() {
            self.along_map(m);
        }
        for m in self.into[k].clone() {
            self.along_map(m);
        }
    }

    fn along_map(&mut self, m: usize) {
        let (a, b, kind) = (self.maps[m].a, self.maps[m].b, self.maps[m].kind);
        let table = self.maps[m].table.clone();
        self.rule = match kind {
            0 => "E",
            1 => "H",
            2 => "P",
            _ => "S/2",
        };
        for (x, &y) in table.iter().enumerate().skip(1) {
            let y = y as usize;
            let (l, h) = {
                let c = &self.places[a].classes[x];
                (c.life, c.hit)
            };
            if y != 0 {
                self.set_life(b, y, l);
                let e = self.places[b].classes[y].end;
                self.set_end(a, x, e);
                if h != NEVER {
                    self.set_hit(b, y, h);
                }
            }
        }
        for r in 2..=LAST {
            let (Some(ta), Some(tb)) = (self.places[a].to[r], self.places[b].to[r]) else {
                break;
            };
            let down = self.along.get(&(ta, tb, kind)).copied();
            let zero = vec![0u16; self.places[ta].classes.len()];
            let down: Vec<u16> = down.map_or(zero, |i| self.maps[i].table.clone());
            let low = self.low(ta, r);
            let high = self.places[tb].high[r];
            for (x, &y) in table.iter().enumerate().skip(1) {
                let y = y as usize;
                let c = self.places[a].classes[x];
                if (c.end as usize) < r {
                    continue;
                }
                let cx = self.cell(a, x, r);
                if (c.life as usize) <= r {
                    // pull
                    let cy = self.cell(b, y, r);
                    let mut kept = EMPTY;
                    for v in members(&cx) {
                        if has(&cy, down[v] as usize) {
                            put(&mut kept, v);
                        }
                    }
                    self.set_cell(a, x, r, &kept);
                }
                if (c.life as usize) >= r {
                    let cx = self.cell(a, x, r);
                    if y != 0 && (self.places[b].classes[y].life as usize) <= r {
                        self.set_cell(b, y, r, &sum(&image(&down, &cx), &high));
                    }
                    if y == 0 && (c.life as usize) == r && count(&cx) == count(&low) {
                        let v = members(&cx).next().unwrap_or(0);
                        self.set_hit(tb, down[v] as usize, r as u8);
                    }
                }
            }
        }
    }

    /// The products of the classes of two places, None if all are 0.
    fn times(&self, x: usize, y: usize) -> Option<(usize, &[u16])> {
        let t = self.products.get(&(x, y))?;
        Some((self.places[y].dim, t))
    }

    fn study_pair(&mut self, i: usize) {
        self.rule = "Leibniz";
        let Pair { x: kx, y: ky, ey } = self.pairs[i];
        self.now = kx;
        let up: Vec<u16> = if ey == ky {
            (0..self.places[ky].classes.len() as u16).collect()
        } else {
            match self.suspend.get(&ky) {
                Some(&m) => self.maps[m].table.clone(),
                None => return,
            }
        };
        let (px, py) = (&self.places[kx], &self.places[ky]);
        let product = (px.n, px.s + py.s, px.f + py.f);
        let Some(&kp) = self.index.get(&product) else {
            return; // too wide
        };
        let nx = px.classes.len();
        let ny = py.classes.len();
        let main = self.times(kx, ey);
        let xy: Vec<Vec<usize>> = (0..nx)
            .map(|x| (0..ny).map(|y| multiply(main, x, up[y] as usize)).collect())
            .collect();
        for (x, row) in xy.iter().enumerate().skip(1) {
            for (y, &z) in row.iter().enumerate().skip(1) {
                let life = self.places[kx].classes[x].life;
                let life = life.min(self.places[ky].classes[y].life);
                self.set_life(kp, z, life);
            }
        }
        self.pair_pages(i, kp, &xy, &up);
    }

    /// The rule on each page.
    fn pair_pages(&mut self, i: usize, kp: usize, xy: &[Vec<usize>], up: &[u16]) {
        let Pair { x: kx, y: ky, ey } = self.pairs[i];
        for r in 2..=LAST {
            let (px, py) = (&self.places[kx], &self.places[ky]);
            let at = (px.n, (px.s + py.s).wrapping_sub(1), px.f + py.f + r);
            if px.s + py.s == 0 || at.1 + at.2 > self.top {
                break;
            }
            let Some(&kt) = self.index.get(&at) else {
                continue;
            };
            let (nx, ny) = (px.classes.len(), py.classes.len());
            let tx = px.to[r];
            let ty = self.places[ey].to[r];
            let (Some(tx), Some(ty)) = (tx, ty) else {
                break;
            };
            // v y' and x w
            let (left, right) = (self.times(tx, ky), self.times(kx, ty));
            if left.is_none() && right.is_none() && self.times(kx, ey).is_none() {
                continue;
            }
            let vy: Vec<Vec<usize>> = (0..self.places[tx].classes.len())
                .map(|v| (0..ny).map(|y| multiply(left, v, y)).collect())
                .collect();
            let xw: Vec<Vec<usize>> = (0..nx)
                .map(|x| {
                    (0..self.places[ty].classes.len())
                        .map(|w| multiply(right, x, w))
                        .collect()
                })
                .collect();
            let high = self.places[kt].high[r];
            for x in 1..nx {
                for y in 1..ny {
                    let cy = self.places[ky].classes[y];
                    if (cy.life as usize) < r {
                        continue;
                    }
                    let y1 = up[y] as usize;
                    let cx = self.places[kx].classes[x];
                    if (cx.end as usize) < r {
                        continue;
                    }
                    let values_x = self.cell(kx, x, r);
                    let values_y = self.cell(ey, y1, r);
                    let mut a = EMPTY;
                    members(&values_x).for_each(|v| put(&mut a, vy[v][y]));
                    let mut b = EMPTY;
                    members(&values_y).for_each(|w| put(&mut b, xw[x][w]));
                    let (k, z) = (kp, xy[x][y]);
                    let target = match z {
                        1.. => {
                            if (self.places[k].classes[z].end as usize) < r {
                                // the product is gone, so x is
                                let e = self.places[k].classes[z].end;
                                self.set_end(kx, x, e);
                                continue;
                            }
                            if (cx.life as usize) >= r {
                                let by = sum(&sum(&a, &b), &high);
                                if (self.places[k].classes[z].life as usize) <= r {
                                    self.set_cell(k, z, r, &by);
                                }
                            }
                            self.cell(k, z, r)
                        }
                        _ => high,
                    };
                    // backwards to x
                    if (cx.life as usize) <= r {
                        let good = sum(&target, &b);
                        let mut kept = EMPTY;
                        for v in members(&values_x) {
                            if has(&good, vy[v][y]) {
                                put(&mut kept, v);
                            }
                        }
                        self.set_cell(kx, x, r, &kept);
                    }
                    // backwards to Ey'
                    if y1 != 0
                        && (cx.life as usize) >= r
                        && (self.places[ey].classes[y1].life as usize) <= r
                    {
                        let good = sum(&target, &a);
                        let mut kept = EMPTY;
                        for w in members(&values_y) {
                            if has(&good, xw[x][w]) {
                                put(&mut kept, w);
                            }
                        }
                        self.set_cell(ey, y1, r, &kept);
                    }
                }
            }
        }
    }
}

fn rows(path: &Path) -> Result<Vec<Vec<String>>, String> {
    let text = fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let split = |l: &str| l.split(',').map(str::to_owned).collect();
    Ok(text.lines().skip(1).map(split).collect())
}

fn number(s: &str) -> Result<usize, String> {
    s.parse().map_err(|_| format!("not a number: {s}"))
}

fn key(row: &[String]) -> Result<Key, String> {
    Ok((number(&row[0])?, number(&row[1])?, number(&row[2])?))
}

/// The vector with ones at the numbers in the text.
fn vector(s: &str) -> Result<u16, String> {
    let mut out = 0;
    for i in s.split_whitespace() {
        out ^= 1 << number(i)?;
    }
    Ok(out)
}

/// The images of all vectors, from those of the basis.
fn table(columns: &[u16]) -> Vec<u16> {
    let mut out = vec![0u16];
    for c in columns {
        out.extend(out.clone().iter().map(|v| v ^ c));
    }
    out
}

type Dimensions = HashMap<Key, usize>;

/// All places in the range, also those of dimension 0.
fn dimensions(dir: &Path, top: usize) -> Result<Dimensions, String> {
    let mut out = Dimensions::new();
    for n in 0..=top {
        for s in 0..=top {
            out.extend((0..=top - s).map(|f| ((n, s, f), 0)));
        }
    }
    for r in rows(&dir.join("dimensions.csv"))? {
        out.insert(key(&r)?, number(&r[3])?);
    }
    for r in rows(&dir.join("moore.csv"))? {
        *out.entry((0, number(&r[0])?, number(&r[1])?)).or_default() += 1;
    }
    Ok(out)
}

/// The places, the last one of dimension 0 for targets in stem -1. A place
/// that is too wide is left out: what goes there is not known.
fn places(dims: &Dimensions, top: usize) -> (Vec<Place>, HashMap<Key, usize>) {
    let mut keys: Vec<Key> = dims
        .iter()
        .filter(|&(_, &d)| d <= WIDE)
        .map(|(&k, _)| k)
        .collect();
    keys.sort_by_key(|&(n, s, f)| (s, n, f));
    let index: HashMap<Key, usize> = keys.iter().enumerate().map(|(i, &k)| (k, i)).collect();
    let nothing = keys.len();
    let dimension = |i: usize| keys.get(i).map_or(0, |k| dims[k]);
    let mut out = Vec::new();
    for (i, &(n, s, f)) in keys.iter().enumerate() {
        let mut to = [None; LAST + 1];
        let mut from = [None; LAST + 1];
        let mut source_known = [true; LAST + 1];
        for r in 2..=LAST {
            if s + f + r <= top + 1 {
                to[r] = if s == 0 {
                    Some(nothing)
                } else {
                    index.get(&(n, s - 1, f + r)).copied()
                };
            }
            if f >= r && s < top {
                from[r] = index.get(&(n, s + 1, f - r)).copied();
                source_known[r] = from[r].is_some();
            }
        }
        let cells = std::array::from_fn(|r| to[r].map_or(EMPTY, |t| full(dimension(t))));
        let mut classes = vec![
            Class {
                life: 2,
                end: NEVER,
                hit: NEVER,
                cells,
            };
            1 << dimension(i)
        ];
        if n > 0 && s == 0 && f == 0 {
            classes[1].life = NEVER; // the identity
        }
        out.push(Place::new(
            (n, s, f),
            dimension(i),
            to,
            from,
            source_known,
            classes,
        ));
    }
    let none = Class {
        life: NEVER,
        end: NEVER,
        hit: 0,
        cells: [EMPTY; LAST + 1],
    };
    let no = [None; LAST + 1];
    out.push(Place::new(
        (0, 0, 0),
        0,
        no,
        no,
        [true; LAST + 1],
        vec![none],
    ));
    (out, index)
}

/// The maps E, H, P and the one to S/2, also where they are 0.
fn maps(
    dir: &Path,
    top: usize,
    dims: &Dimensions,
    index: &HashMap<Key, usize>,
) -> Result<Vec<Map>, String> {
    let mut out = Vec::new();
    for (kind, file) in ["E.csv", "H.csv", "P.csv", "to_moore.csv"]
        .iter()
        .enumerate()
    {
        let mut columns: HashMap<Key, Vec<u16>> = HashMap::new();
        for r in rows(&dir.join(file))? {
            let k = key(&r)?;
            // beyond the last sphere all are stable
            let d = dims[&(k.0.min(top), k.1, k.2)];
            columns.entry(k).or_insert_with(|| vec![0; d])[number(&r[3])?] = vector(&r[4])?;
        }
        let last = if kind == 2 { 2 * top } else { top };
        for (&(m, s, f), &a) in index.iter().filter(|(k, _)| k.0 > 0) {
            for n in if m == top { m..=last } else { m..=m } {
                let to = match kind {
                    0 if n < top => (n + 1, s, f),
                    1 if n >= 2 && s + 1 >= n && f >= 1 => ((2 * n - 1).min(top), s + 1 - n, f - 1),
                    2 if n >= 3 && n % 2 == 1 => (n / 2, s + n / 2 - 1, f + 2),
                    3 if n >= 3 && n % 2 == 1 && s + 2 >= n && f >= 1 => (0, s + 2 - n, f - 1),
                    _ => continue,
                };
                if let Some(&b) = index.get(&to) {
                    let zero = || vec![0; dims[&(m, s, f)]];
                    let columns = columns.get(&(n, s, f)).cloned().unwrap_or_else(zero);
                    let table = table(&columns);
                    out.push(Map { a, b, table, kind });
                }
            }
        }
    }
    out.sort_by_key(|m| (m.a, m.kind, m.b));
    Ok(out)
}

fn products(dir: &Path, top: usize, e: &Engine) -> Result<Table, String> {
    let mut out = Table::new();
    for r in rows(&dir.join("compositions.csv"))? {
        let x = key(&r)?;
        let y = ((x.0 + x.1).min(top), number(&r[4])?, number(&r[5])?);
        let (i, j) = (number(&r[3])?, number(&r[6])?);
        let xy = (x.0, x.1 + y.1, x.2 + y.2);
        if let (Some(&a), Some(&b), Some(_)) = (e.index.get(&x), e.index.get(&y), e.index.get(&xy))
        {
            let (d, width) = (e.places[a].dim, e.places[b].dim);
            let t = out
                .entry((a, b))
                .or_insert_with(|| vec![0; d * width].into());
            t[i * width + j] = vector(&r[7])?;
        }
    }
    Ok(out)
}

/// The pairs (x, y') for which one of the products in the rule is not 0.
fn pairs(top: usize, e: &Engine) -> Vec<Pair> {
    let mut found: BTreeSet<Key> = BTreeSet::new();
    let mut add = |(n, s, f): Key, (s2, f2): (usize, usize)| {
        let at = |m: usize| e.index.get(&(m.min(top), s2, f2)).copied();
        if n + s >= 2
            && let (Some(&x), Some(y), Some(ey)) =
                (e.index.get(&(n, s, f)), at(n + s - 1), at(n + s))
        {
            found.insert((x, y, ey));
        }
    };
    for &(a, b) in e.products.keys() {
        let (p, q) = (&e.places[a], &e.places[b]);
        add((p.n, p.s, p.f), (q.s, q.f));
        for r in 2..=LAST {
            if p.f > r {
                add((p.n, p.s + 1, p.f - r), (q.s, q.f));
            }
            if q.f > r {
                add((p.n, p.s, p.f), (q.s + 1, q.f - r));
            }
        }
    }
    found
        .into_iter()
        .map(|(x, y, ey)| Pair { x, y, ey })
        .collect()
}

/// By place, the pairs whose rule reads or changes it.
fn pairs_at(e: &Engine) -> Vec<Vec<usize>> {
    let mut out = vec![Vec::new(); e.places.len()];
    for (i, p) in e.pairs.iter().enumerate() {
        let (a, b) = (&e.places[p.x], &e.places[p.y]);
        let (n, s, f) = (a.n, a.s + b.s, a.f + b.f);
        let mut at = vec![p.x, p.y, p.ey];
        at.extend(e.index.get(&(n, s, f)));
        at.extend(a.to.iter().chain(&e.places[p.ey].to).flatten());
        if s > 0 {
            at.extend((2..=LAST).filter_map(|r| e.index.get(&(n, s - 1, f + r))));
        }
        at.sort_unstable();
        at.dedup();
        at.into_iter().for_each(|k| out[k].push(i));
    }
    out
}

fn read_stable(path: &Path, top: usize, e: &mut Engine) -> Result<(), String> {
    e.rule = "input";
    for r in rows(path)? {
        let n = match r[0].as_str() {
            "S" => top,
            "M" => 0,
            sphere => number(sphere)?, // a fact decided elsewhere
        };
        let Some(&k) = e.index.get(&(n, number(&r[1])?, number(&r[2])?)) else {
            continue;
        };
        let (x, page) = (number(&r[3])?, number(&r[6])?);
        e.set_life(k, x, number(&r[4])? as u8);
        if page > 0 && e.places[k].to[page].is_some() {
            let mut values = EMPTY;
            for v in r[7].split_whitespace() {
                put(&mut values, number(v)?);
            }
            e.set_cell(k, x, page, &values);
        }
        e.set_end(k, x, number(&r[5])? as u8);
        let hit = number(&r[8])?;
        if hit > 0 {
            e.set_hit(k, x, hit as u8);
        }
    }
    Ok(())
}

fn write(path: &Path, e: &Engine) -> Result<(), String> {
    let mut text = String::from(
        "sphere,stem,filtration,class,life,end,hit,cells
",
    );
    for p in &e.places[..e.places.len() - 1] {
        for (x, c) in p.classes.iter().enumerate().skip(1) {
            let mut cells = String::new();
            for r in (2..=LAST).filter(|&r| p.to[r].is_some()) {
                if (c.life as usize) <= r && (c.end as usize) >= r {
                    let v: Vec<String> = members(&c.cells[r]).map(|v| v.to_string()).collect();
                    let _ = write!(cells, "{r}:{};", v.join(" "));
                }
            }
            let (life, end, hit) = (c.life, c.end, c.hit);
            let at = format!("{},{},{},{x}", p.n, p.s, p.f);
            let _ = writeln!(text, "{at},{life},{end},{hit},{cells}");
        }
    }
    fs::write(path, text).map_err(|e| format!("{}: {e}", path.display()))
}

fn run(dir: &Path, stable: &Path, out: &Path, top: usize, leibniz: bool) -> Result<bool, String> {
    let start = Instant::now();
    let dims = dimensions(dir, top)?;
    let (places, index) = places(&dims, top);
    println!(
        "{} places, left out as too wide: {}",
        index.len(),
        dims.len() - index.len()
    );
    let maps = maps(dir, top, &dims, &index)?;
    let mut e = Engine::new(top, places, index, maps);
    if leibniz {
        e.products = products(dir, top, &e)?;
        e.pairs = pairs(top, &e);
        e.pairs_at = pairs_at(&e);
        e.dirty_pairs = (0..e.pairs.len()).collect();
    }
    println!(
        "{} maps, {} pairs for the Leibniz rule",
        e.maps.len(),
        e.pairs.len()
    );
    read_stable(stable, top, &mut e)?;
    while !(e.dirty.is_empty() && e.dirty_pairs.is_empty()) {
        while let Some(k) = e.dirty.pop_first() {
            e.study(k);
        }
        for i in std::mem::take(&mut e.dirty_pairs) {
            e.study_pair(i);
        }
        println!("{:.1} s", start.elapsed().as_secs_f64());
    }
    for (rule, count) in &e.counts {
        println!("{rule}: {count} steps");
    }
    e.disputes
        .iter()
        .for_each(|d| println!("CONTRADICTION {d}"));
    write(out, &e)?;
    Ok(e.disputes.is_empty())
}

const USAGE: &str = "usage: unadams-pages TOP DIR STABLE OUT [--naturality-only]
  TOP     the largest stem + filtration, as given to unadams
  DIR     what unadams wrote with --compositions --moore
  STABLE  the differentials of S and S/2 (see the README)
  OUT     the file to write";

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    let (options, args): (Vec<_>, Vec<_>) = args.into_iter().partition(|a| a.starts_with("--"));
    let leibniz = options.is_empty();
    let (Some([top, dir, stable, out]), true) = (
        args.first_chunk::<4>().filter(|_| args.len() == 4),
        leibniz || options == ["--naturality-only"],
    ) else {
        eprintln!("{USAGE}");
        process::exit(2);
    };
    let done = number(top).and_then(|top| {
        run(
            Path::new(dir),
            Path::new(stable),
            Path::new(out),
            top,
            leibniz,
        )
    });
    match done {
        Ok(true) => {}
        Ok(false) => process::exit(1),
        Err(error) => {
            eprintln!("{error}");
            process::exit(1);
        }
    }
}
