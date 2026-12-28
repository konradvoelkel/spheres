//! E2 of the unstable Adams spectral sequence at 2, for all spheres at once,
//! with the maps E, H and P of the EHP sequence.

mod algebra;
mod linear;
mod moore;
mod parallel;
mod products;
mod resolution;

use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::time::Instant;
use std::{env, fs, io, process, thread};

use moore::Moore;
use parallel::parallel_map;
use products::Lifts;
use resolution::{Maps, Spheres};

const USAGE: &str = "usage: unstable-ext TOP [--out DIR] [--threads N] [--compositions] [--moore]
  TOP   the largest stem + filtration
  DIR   where dimensions.csv, E.csv, H.csv and P.csv are written,
        compositions.csv if they are asked for, and with --moore the maps
        to Ext of S/2 (moore.csv, moore_products.csv, to_moore.csv)";

struct Options {
    top: usize,
    out: Option<PathBuf>,
    threads: usize,
    compositions: bool,
    moore: bool,
}

fn options() -> Option<Options> {
    let mut args = env::args().skip(1);
    let mut top = None;
    let mut out = None;
    let mut compositions = false;
    let mut moore = false;
    let mut threads = thread::available_parallelism().map_or(1, |n| n.get());
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--out" => out = Some(PathBuf::from(args.next()?)),
            "--threads" => threads = args.next()?.parse().ok().filter(|&n| n > 0)?,
            "--compositions" => compositions = true,
            "--moore" => moore = true,
            _ if top.is_none() => top = arg.parse().ok().filter(|t| (1..=126).contains(t)),
            _ => return None,
        }
    }
    top.map(|top| Options {
        top,
        out,
        threads,
        compositions,
        moore,
    })
}

fn write(spheres: &Spheres, maps: &Maps, dir: &Path) -> io::Result<()> {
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
                    let (stem, index) = place(spheres, from, f, i);
                    let image: Vec<String> = image
                        .iter()
                        .map(|&j| place(spheres, to, up, j as usize).1.to_string())
                        .collect();
                    let _ = writeln!(text, "{from},{stem},{f},{index},{}", image.join(" "));
                }
            }
        }
        fs::write(dir.join(format!("{name}.csv")), text)?;
    }
    Ok(())
}

/// The stem of a generator and its number in that place.
fn place(spheres: &Spheres, n: usize, f: usize, i: usize) -> (usize, usize) {
    let g = &spheres.generators[spheres.stand_in(n)][f];
    let t = g[i].t;
    (t - f, i - g.partition_point(|g| g.t < t))
}

fn write_compositions(spheres: &Spheres, maps: &Maps, lifts: &Lifts, dir: &Path) -> io::Result<()> {
    let all: Vec<usize> = (1..=spheres.top).collect();
    let parts = parallel_map(spheres.threads, &all, |&n| {
        let mut text = String::new();
        for c in lifts.compositions(maps, n) {
            let ((f, i), (g, j)) = (c.left, c.right);
            let (stem, index) = place(spheres, n, f, i);
            let (stem2, index2) = place(spheres, n + stem, g, j);
            let image: Vec<String> = c
                .image
                .iter()
                .map(|&k| place(spheres, n, f + g, k as usize).1.to_string())
                .collect();
            let image = image.join(" ");
            let _ = writeln!(text, "{n},{stem},{f},{index},{stem2},{g},{index2},{image}");
        }
        text
    });
    let head = "sphere,stem,filtration,index,stem2,filtration2,index2,image\n";
    fs::write(
        dir.join("compositions.csv"),
        head.to_owned() + &parts.concat(),
    )
}

fn write_moore(spheres: &Spheres, moore: &Moore, dir: &Path) -> io::Result<()> {
    let top = spheres.top;
    let mut classes = String::from("stem,filtration,index,cell,sphere_classes\n");
    let mut map = String::from("sphere,stem,filtration,index,image\n");
    let number = |f: usize, g: usize| place(spheres, top, f, g).1.to_string();
    for t in 0..=top {
        for f in 0..=t {
            let here = moore.place(f, t);
            let cells = [("bottom", here.bottom.iter().map(|&g| vec![g]).collect())]
                .into_iter()
                .chain([("top", here.top.clone())]);
            let mut index = 0;
            for (cell, elements) in cells {
                for x in elements {
                    let x: Vec<String> = x.iter().map(|&g| number(f, g)).collect();
                    let _ = writeln!(classes, "{},{f},{index},{cell},{}", t - f, x.join(" "));
                    index += 1;
                }
            }
            for n in 1..=(top - t) / 2 {
                if 2 * n + 1 > top {
                    continue;
                }
                for (i, image) in moore.images(n, f, t + 2 * n, &here).iter().enumerate() {
                    if !image.is_empty() {
                        let image: Vec<String> = image.iter().map(u32::to_string).collect();
                        let _ = writeln!(
                            map,
                            "{},{},{},{i},{}",
                            2 * n + 1,
                            t + 2 * n - f - 1,
                            f + 1,
                            image.join(" ")
                        );
                    }
                }
            }
        }
    }
    let mut products = String::from("stem,filtration,index,stem2,filtration2,index2,image\n");
    for x in moore.products() {
        let ((f, t, i), (g, y)) = (x.left, x.right);
        let (stem2, j) = place(spheres, top, g, y);
        let image: Vec<String> = x.image.iter().map(u32::to_string).collect();
        let _ = writeln!(
            products,
            "{},{f},{i},{stem2},{g},{j},{}",
            t - f,
            image.join(" ")
        );
    }
    fs::write(dir.join("moore_products.csv"), products)?;
    fs::write(dir.join("moore.csv"), classes)?;
    fs::write(dir.join("to_moore.csv"), map)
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
    let Some(Options {
        top,
        out,
        threads,
        compositions,
        moore,
    }) = options()
    else {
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
    let maps = spheres.maps();
    let mut done = out
        .as_deref()
        .map_or(Ok(()), |dir| write(&spheres, &maps, dir));
    if let Some(dir) = out.as_deref().filter(|_| moore && done.is_ok()) {
        let moore = Moore::new(&spheres);
        eprintln!("map to Ext of S/2: {:.1} s", start.elapsed().as_secs_f64());
        done = write_moore(&spheres, &moore, dir);
        eprintln!("with products: {:.1} s", start.elapsed().as_secs_f64());
    }
    if compositions && done.is_ok() {
        let mut lifts = Lifts::new(&spheres);
        for v in 1..top {
            lifts.extend(v);
            eprintln!(
                "compositions, second factor {v}: {:.1} s, {} MB",
                start.elapsed().as_secs_f64(),
                peak().unwrap_or(0)
            );
        }
        let (values, terms) = lifts.size();
        eprintln!("{values} values with {terms} terms");
        if let Some(dir) = &out {
            done = write_compositions(&spheres, &maps, &lifts, dir);
        }
    }
    if let Err(error) = done {
        eprintln!("{}: {error}", out.unwrap_or_default().display());
        process::exit(1);
    }
}
