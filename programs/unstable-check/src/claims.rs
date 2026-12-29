//! What is checked. No statement depends on a choice of basis: each is about a place of
//! dimension 1, about all classes of a place, or about ranks, images and kernels of maps.
//! A place is (sphere, stem, Adams filtration). A class is a set of bits over the
//! generators of its place.

use super::*;

struct World {
    alg: Algebra,
    res: HashMap<usize, Resolution>,
}

impl World {
    /// Resolves S^n through stem + filtration `top` and filtration `fmax`.
    fn resolve(&mut self, n: usize, top: usize, fmax: usize) {
        let r = resolve(&mut self.alg, n, n + top, fmax);
        assert!(self.res.insert(n, r).is_none());
    }
    fn dim(&self, n: usize, s: usize, f: usize) -> usize {
        self.res[&n].classes(s, f).len()
    }
    /// The generators in the class `bits`.
    fn cocycle(&self, n: usize, s: usize, f: usize, bits: u32) -> Vec<usize> {
        let classes = self.res[&n].classes(s, f);
        assert!(bits >> classes.len() == 0);
        classes
            .into_iter()
            .enumerate()
            .filter(|(i, _)| bits >> i & 1 == 1)
            .map(|(_, g)| g)
            .collect()
    }
    /// The class on `src` whose value on a generator g says whether `cocycle` is odd on the lift of g.
    fn pull_back(
        &self,
        lift: &Lift,
        i: usize,
        src: usize,
        s: usize,
        f: usize,
        cocycle: &[usize],
    ) -> u32 {
        let mut out = 0;
        for (k, g) in self.res[&src].classes(s, f).into_iter().enumerate() {
            // the generators of the cocycle have the degree of g, so only the empty monomial meets them
            let odd = lift.values[i][&g].iter().filter(|&&(h, m)| {
                cocycle.contains(&(h as usize)) && {
                    assert!(m == 0);
                    true
                }
            });
            if odd.count() % 2 == 1 {
                out |= 1 << k;
            }
        }
        out
    }
    /// E^k on the whole of E_2(S^n) at (s, f): the images of the basis.
    fn sus(&mut self, n: usize, s: usize, f: usize, k: usize) -> Vec<u32> {
        let (src, tgt) = (&self.res[&(n + k)], &self.res[&n]);
        let l = lift(&mut self.alg, src, 0, tgt, k, &[0], f, n + k + s + f);
        (0..self.dim(n, s, f))
            .map(|i| {
                let y = self.cocycle(n, s, f, 1 << i);
                self.pull_back(&l, f, n + k, s, f, &y)
            })
            .collect()
    }
    /// y -> x o y for x on S^n at (sx, fx) and y at (sy, fy) on S^{n+sx+fx}, the sphere that
    /// the fx-th suspension of a class of S^{n+sx} lives on: the images of the basis of y.
    fn compose_left(&mut self, n: usize, x: (usize, usize, u32), sy: usize, fy: usize) -> Vec<u32> {
        let m = n + x.0 + x.1;
        let start = self.cocycle(n, x.0, x.1, x.2);
        let (src, tgt) = (&self.res[&n], &self.res[&m]);
        let l = lift(&mut self.alg, src, x.1, tgt, 0, &start, fy, m + sy + fy);
        (0..self.dim(m, sy, fy))
            .map(|i| {
                let y = self.cocycle(m, sy, fy, 1 << i);
                self.pull_back(&l, fy, n, x.0 + sy, x.1 + fy, &y)
            })
            .collect()
    }
    /// x o (E^fx y) for y on S^{n+sx}.
    fn composites(&mut self, n: usize, x: (usize, usize, u32), sy: usize, fy: usize) -> Vec<u32> {
        let e = self.sus(n + x.0, sy, fy, x.1);
        let c = self.compose_left(n, x, sy, fy);
        e.iter().map(|&v| apply(&c, v)).collect()
    }
}

/// A linear map given by the images of the basis.
fn apply(map: &[u32], v: u32) -> u32 {
    map.iter()
        .enumerate()
        .filter(|(i, _)| v >> i & 1 == 1)
        .fold(0, |a, (_, &w)| a ^ w)
}

fn all(map: &[u32]) -> std::ops::Range<u32> {
    0..1 << map.len()
}

/// The image of a map, as the set of its values.
fn image(map: &[u32]) -> std::collections::BTreeSet<u32> {
    all(map).map(|v| apply(map, v)).collect()
}

fn holds(n: usize, text: &str) {
    println!("{n:>2}. {text}");
}

pub fn run() {
    let start = std::time::Instant::now();
    let mut w = World {
        alg: Algebra::new(92),
        res: HashMap::new(),
    };
    for (n, top, fmax) in [
        (6, 77, 11),
        (7, 83, 14),
        (8, 78, 12),
        (9, 83, 14),
        (11, 78, 12),
        (69, 78, 12),
    ] {
        w.resolve(n, top, fmax);
    }
    // targets of the chain maps of composites with a small second factor
    for (n, top) in [
        (32, 54),
        (30, 55),
        (35, 55),
        (59, 21),
        (63, 24),
        (65, 24),
        (67, 24),
    ] {
        w.resolve(n, top, 10);
    }
    for (n, s, f, d) in [
        (7, 3, 1, 1),
        (7, 50, 6, 1),
        (63, 20, 4, 1),
        (65, 20, 4, 1),
        (67, 20, 4, 1),
        (9, 49, 7, 1),
        (9, 48, 10, 1),
    ] {
        assert_eq!(w.dim(n, s, f), d, "dimension at ({n},{s},{f})");
    }
    let nu = (3, 1, 1);

    // ----- d_3 x != 0 for the class x of (7,50,6)
    let xk = w.compose_left(7, (50, 6, 1), 20, 4)[0];
    assert!(xk != 0);
    holds(1, "x o kappabar != 0 in (7,70,10)");

    let stable_w = w.sus(8, 67, 9, 61);
    let e3 = w.sus(8, 67, 9, 3);
    let nu_on = w.compose_left(7, nu, 67, 9);
    assert_eq!(image(&stable_w).len(), 2);
    for y in all(&e3) {
        let expected = if apply(&stable_w, y) != 0 { xk } else { 0 };
        assert_eq!(apply(&nu_on, apply(&e3, y)), expected);
    }
    holds(
        2,
        "for y in (8,67,9): nu_7 o E^2 y = x o kappabar if y is not stably 0, else 0",
    );

    let y_kappa = w.compose_left(7, (49, 9, 1), 20, 4);
    let y_kappa2 = w.compose_left(7, (49, 9, 2), 20, 4);
    let bk: Vec<u32> = vec![y_kappa[0], y_kappa2[0]];
    assert_eq!(image(&bk).len(), 2);
    let b_kappa = *image(&bk).iter().max().unwrap();
    let dies = w.sus(7, 49, 9, 4);
    let kernel: Vec<u32> = all(&bk).filter(|&y| apply(&bk, y) == 0).collect();
    assert_eq!(kernel.len(), 2);
    holds(
        3,
        "y -> y o kappabar on (7,49,9) has rank 1; call its value b o kappabar",
    );
    println!(
        "    its kernel is {}0 on S^11",
        if apply(&dies, kernel[1]) == 0 {
            ""
        } else {
            "not "
        }
    );

    let stable_v = w.sus(8, 66, 12, 61);
    let e3v = w.sus(8, 66, 12, 3);
    let nu_on_v = w.compose_left(7, nu, 66, 12);
    assert_eq!(image(&stable_v).len(), 2);
    for v in all(&e3v) {
        let expected = if apply(&stable_v, v) != 0 { b_kappa } else { 0 };
        assert_eq!(apply(&nu_on_v, apply(&e3v, v)), expected);
    }
    holds(
        4,
        "for v in (8,66,12): nu_7 o E^2 v = b o kappabar if v is not stably 0, else 0",
    );

    // d_2 w = 0 for a lift w of the stable class: it comes from S^6, the value from there too
    let from6 = w.sus(6, 67, 9, 2);
    assert!(all(&from6).any(|y| apply(&stable_w, apply(&from6, y)) != 0));
    let from6d = w.sus(6, 66, 11, 2);
    let stable_z = w.sus(8, 66, 11, 61);
    assert!(image(&from6d)
        .iter()
        .all(|&z| z == 0 || apply(&stable_z, z) != 0));
    holds(5, "a lift of the stable class comes from S^6, and E^2 of (6,66,11) has no class that is stably 0");

    // b o kappabar is not a d_2 boundary
    let e2z = w.sus(7, 70, 11, 2);
    let e2t = w.sus(7, 69, 13, 2);
    assert!(apply(&e2t, b_kappa) != 0);
    let mut composite = std::collections::BTreeSet::from([0]);
    for a in 1..1 << w.dim(7, 52, 8) {
        assert_eq!(w.dim(59, 18, 3), 1);
        composite.extend(w.composites(7, (52, 8, a), 18, 3));
    }
    assert!(composite.iter().any(|&c| apply(&e2z, c) != 0));
    let kernel = all(&e2z).filter(|&z| apply(&e2z, z) == 0).count();
    assert!(kernel * 2 == 1 << e2z.len() && composite.len() == 2);
    holds(6, "(7,70,11) is spanned by ker E^2 and a composite (7,52,8) o (59,18,3); E^2(b o kappabar) != 0");

    // ----- d_3 p = 0 for the class p of (9,49,7)
    let mk = w.compose_left(9, (48, 10, 1), 20, 4)[0];
    assert!(mk != 0);
    holds(7, "m o kappabar != 0 in (9,68,14)");

    assert_eq!(w.dim(9, 69, 12), 1);
    let mut spans = false;
    for a in 1..1 << w.dim(9, 21, 5) {
        spans |= w.composites(9, (21, 5, a), 48, 7).iter().any(|&c| c != 0);
    }
    assert!(spans);
    holds(8, "(9,69,12) is a composite (9,21,5) o (30,48,7)");

    assert_eq!(w.dim(9, 23, 3), 1);
    let pk = w.compose_left(9, (49, 7, 1), 20, 4)[0];
    let products = w.composites(9, (23, 3, 1), 46, 8);
    assert!(image(&products).contains(&pk) && pk != 0);
    holds(9, "p o kappabar != 0 is a composite (9,23,3) o (32,46,8)");

    println!("all hold ({:.0?})", start.elapsed());
}
