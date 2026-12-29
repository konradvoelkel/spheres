"""The program for Ext over R (programs/rmot) against the scripts it follows."""

import shutil
import subprocess
from pathlib import Path

import ext_motivic_r as R
import ext_motivic_r_products as P
import pytest

PROGRAM = Path(__file__).resolve().parent.parent / "programs" / "rmot"

if shutil.which("cargo") is None:
    pytest.skip("needs cargo", allow_module_level=True)


def rmot(*args: int | str) -> str:
    run = ["cargo", "run", "--release", "--locked", "--quiet", "--"]
    done = subprocess.run(
        [*run, *map(str, args)], cwd=PROGRAM, capture_output=True, text=True
    )
    assert done.returncode == 0, done.stderr
    return done.stdout


def test_the_stored_table() -> None:
    assert rmot("table", R.TOP, R.COWEIGHT) == R.FILE.read_text("utf-8")


def test_resolution_and_products_as_in_python() -> None:
    top, total, last, coweight = 34, 28, 14, 10
    res = P.Resolution(top)
    lines = [
        f"{f} {i} {t} {w}"
        + "".join(f" {'.'.join(map(str, s))}:{g}" for s, g in boundary)
        for f, stage in enumerate(res.stages)
        for i, (t, w, boundary) in enumerate(stage)
    ]
    assert rmot("resolution", top).splitlines() == lines

    found = P.Algebra(res, coweight, last, total)
    lines = [
        f"class {c} {s} {f} {i} {'-' if r is None else r} "
        + ",".join(map(str, R.bits(x)))
        for (c, s, f, i), (x, r) in found.classes.items()
    ]
    lines += [f"generator {c} {s} {f} {i}" for c, s, f, i in found.maps]
    lines += [
        "product "
        + " ".join(map(str, g + x))
        + "".join(f" {s},{i},{k}" for s, i, k in terms)
        for (g, x), terms in found.products.items()
    ]
    assert len(found.products) > 1000
    assert rmot("products", top, total, last, coweight).splitlines() == lines
