//! E2 of the unstable Adams spectral sequence at 2, for all spheres at once,
//! with the maps E, H and P of the EHP sequence.

mod algebra;
mod linear;
mod parallel;
mod resolution;

use std::fmt::Write as _;
use std::path::PathBuf;
use std::time::Instant;
use std::{env, fs, io, process, thread};

use resolution::Spheres;

const USAGE: &str = "usage: unstable-ext TOP [--out DIR] [--threads N]
  TOP   the largest stem + filtration
  DIR   where dimensions.csv, E.csv, H.csv and P.csv are written";

struct Options {
    top: usize,
    out: Option<PathBuf>,
    threads: usize,
}

fn options() -> Option<Options> {
    let mut args = env::args().skip(1);
    let mut top = None;
    let mut out = None;
    let mut threads = thread::available_parallelism().map_or(1, |n| n.get());
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--out" => out = Some(PathBuf::from(args.next()?)),
            "--threads" => threads = args.next()?.parse().ok().filter(|&n| n > 0)?,
            _ if top.is_none() => top = arg.parse().ok().filter(|t| (1..=126).contains(t)),
            _ => return None,
        }
    }
    top.map(|top| Options { top, out, threads })
}

fn write(spheres: &Spheres, dir: &PathBuf) -> io::Result<()> {
    fs::create_dir_all(dir)?;
    let top = spheres.top;
    let mut text = String::from("sphere,stem,filtration,dimension\n");
    for n in 1..=top {
        for t in 0..=top {
            for f in 0..=t {
                let count = spheres.in_degree(n, f, t).len();
                if count > 0 {
                    let _ = writeln!(text, "{n},{},{f},{count}", t - f);
                }
            }
        }
    }
    fs::write(dir.join("dimensions.csv"), text)?;

    let maps = spheres.maps();
    // a class is sphere, stem, filtration and its number in that place
    let class = |n: usize, f: usize, i: usize| {
        let g = &spheres.generators[spheres.stand_in(n)][f];
        let t = g[i].t;
        (t - f, f, i - g.partition_point(|g| g.t < t))
    };
    for (name, map) in [("E", &maps.e), ("H", &maps.h), ("P", &maps.p)] {
        let mut text = String::from("sphere,stem,filtration,index,image\n");
        for (n, by_filtration) in map.iter().enumerate() {
            for (f, images) in by_filtration.iter().enumerate() {
                for (i, image) in images.iter().enumerate().filter(|(_, x)| !x.is_empty()) {
                    let (from, to, up) = match name {
                        "E" => (n, n + 1, f),
                        "H" => (n + 1, 2 * n + 1, f.wrapping_sub(1)),
                        _ => (2 * n + 1, n, f + 2),
                    };
                    let (stem, _, index) = class(from, f, i);
                    let image: Vec<String> = image
                        .iter()
                        .map(|&j| class(to, up, j as usize).2.to_string())
                        .collect();
                    let _ = writeln!(text, "{from},{stem},{f},{index},{}", image.join(" "));
                }
            }
        }
        fs::write(dir.join(format!("{name}.csv")), text)?;
    }
    Ok(())
}

/// The largest amount of memory used so far in MB, where the system tells.
fn peak() -> Option<usize> {
    let status = fs::read_to_string("/proc/self/status").ok()?;
    let line = status.lines().find(|l| l.starts_with("VmHWM:"))?;
    line.split_whitespace()
        .nth(1)?
        .parse::<usize>()
        .ok()
        .map(|kb| kb / 1024)
}

fn main() {
    let Some(Options { top, out, threads }) = options() else {
        eprintln!("{USAGE}");
        process::exit(2);
    };
    let start = Instant::now();
    let mut spheres = Spheres::new(top, threads);
    eprintln!("algebra: {:.1} s", start.elapsed().as_secs_f64());
    for t in 1..=top {
        spheres.extend(t);
        eprintln!(
            "stem + filtration {t}: {:.1} s, {} MB",
            start.elapsed().as_secs_f64(),
            peak().unwrap_or(0)
        );
    }
    if let Some(dir) = out
        && let Err(error) = write(&spheres, &dir)
    {
        eprintln!("{}: {error}", dir.display());
        process::exit(1);
    }
}
