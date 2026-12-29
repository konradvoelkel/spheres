//! Ext over the R-motivic Steenrod algebra at the prime 2.

mod algebra;
mod bits;
mod ext;
mod products;
mod resolution;

use algebra::Algebra;
use std::collections::BTreeMap;
use std::io::Write;
use std::time::Instant;

const USAGE: &str = "usage: rmot table TOP COWEIGHT
       rmot resolution TOP
       rmot products TOP TOTAL LAST COWEIGHT

table       the rho-Bockstein differentials by degree, as data/ext/motivic-r-2.json
resolution  the generators with their boundaries
products    the generators of Ext over F_2[rho] and the products of the algebra generators,
            filtrations to LAST and stem + filtration to TOTAL
TOP is the largest stem + filtration of the resolution. The result goes to standard output,
times to standard error.";

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let numbers: Option<Vec<usize>> = args.iter().skip(1).map(|a| a.parse().ok()).collect();
    let (Some(what), Some(n)) = (args.first(), numbers) else {
        eprintln!("{USAGE}");
        std::process::exit(2);
    };
    let wanted = match what.as_str() {
        "table" => 2,
        "resolution" => 1,
        "products" => 4,
        _ => usize::MAX,
    };
    if n.len() != wanted || n[0] > 250 {
        eprintln!("{USAGE}");
        std::process::exit(2);
    }
    let start = Instant::now();
    let mut alg = Algebra::new(n[0]);
    let stages = resolution::resolution(&mut alg);
    let generators: usize = stages.iter().map(Vec::len).sum();
    let terms: usize = stages.iter().flatten().map(|g| g.boundary.len()).sum();
    eprintln!(
        "resolution to {}: {generators} generators, {terms} terms, {:.1?}",
        n[0],
        start.elapsed()
    );
    let mut out = std::io::BufWriter::new(std::io::stdout().lock());
    match what.as_str() {
        "table" => table(&mut out, &mut alg, &stages, n[0], n[1] as i32),
        "resolution" => dump(&mut out, &alg, &stages),
        _ => {
            let p = products::products(&mut alg, &stages, n[3] as i32, n[2], n[1] as i32);
            eprintln!(
                "{} classes, {} algebra generators, {} products, {:.1?}",
                p.classes.len(),
                p.generators.len(),
                p.products.len(),
                start.elapsed()
            );
            write_products(&mut out, &p)
        }
    }
    .and_then(|()| out.flush())
    .expect("standard output");
}

fn table(
    out: &mut impl Write,
    alg: &mut Algebra,
    stages: &ext::Stages,
    top: usize,
    coweight: i32,
) -> std::io::Result<()> {
    let mut count: BTreeMap<(i32, usize, i32, i32), usize> = BTreeMap::new();
    for c in 0..=coweight {
        for f in 0..stages.len() {
            for (g, _, _, r) in ext::bars(alg, stages, c, f) {
                if r != 0 {
                    let s = ext::stem(stages, f, g);
                    *count.entry((s, f, s - c, r)).or_default() += 1;
                }
            }
        }
    }
    let generators: usize = stages.iter().map(Vec::len).sum();
    writeln!(out, "{{")?;
    writeln!(
        out,
        " \"kind\": \"rho-Bockstein differentials from Ext over C to Ext over R at the prime 2, by degree\","
    )?;
    writeln!(out, " \"program\": \"scripts/tables/ext_motivic_r.py\",")?;
    writeln!(out, " \"stem_plus_filtration_of_the_target_to\": {top},")?;
    writeln!(out, " \"coweight_to\": {coweight},")?;
    writeln!(out, " \"generators\": {generators},")?;
    writeln!(
        out,
        " \"columns\": [\n  \"stem\",\n  \"f\",\n  \"w\",\n  \"r\",\n  \"number\"\n ],"
    )?;
    writeln!(out, " \"rows\": [")?;
    let rows: Vec<String> = count
        .iter()
        .map(|((s, f, w, r), n)| format!("  [{s},{f},{w},{r},{n}]"))
        .collect();
    writeln!(out, "{}\n ]\n}}", rows.join(",\n"))
}

/// One line for each generator: filtration, number, degree, weight and the terms sequence:generator.
fn dump(out: &mut impl Write, alg: &Algebra, stages: &ext::Stages) -> std::io::Result<()> {
    for (f, stage) in stages.iter().enumerate() {
        for (i, g) in stage.iter().enumerate() {
            write!(out, "{f} {i} {} {}", g.t, g.w)?;
            for &(s, h) in &g.boundary {
                let word: Vec<String> = alg.seqs[s as usize].iter().map(u16::to_string).collect();
                write!(out, " {}:{h}", word.join("."))?;
            }
            writeln!(out)?;
        }
    }
    Ok(())
}

/// `class c s f i r cocycle`, `generator c s f i` and `product c s f i c s f i stem,number,power ...`.
fn write_products(out: &mut impl Write, p: &products::Products) -> std::io::Result<()> {
    for ((c, s, f, i), x, r) in &p.classes {
        let x: Vec<String> = x.ones().map(|g| g.to_string()).collect();
        let r = r.map_or("-".into(), |r| r.to_string());
        writeln!(out, "class {c} {s} {f} {i} {r} {}", x.join(","))?;
    }
    for (c, s, f, i) in &p.generators {
        writeln!(out, "generator {c} {s} {f} {i}")?;
    }
    for (g, x, terms) in &p.products {
        write!(
            out,
            "product {} {} {} {} {} {} {} {}",
            g.0, g.1, g.2, g.3, x.0, x.1, x.2, x.3
        )?;
        for (s, i, k) in terms {
            write!(out, " {s},{i},{k}")?;
        }
        writeln!(out)?;
    }
    Ok(())
}
