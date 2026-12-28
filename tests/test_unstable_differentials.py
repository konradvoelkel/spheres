"""The unstable Adams differentials by our own rules (unstable-pages, in programs/unstable-ext), from the resolution to
the orders of groups, in a small range. The fixture is the part of the data of Lin, Wang and Xu (Zenodo 14875701,
CC BY 4.0) up to stem + filtration 30."""

import json
import re
import shutil
import subprocess
from pathlib import Path

import pytest
import unstable_compare_pages as cp
import unstable_input as ui
from atlas.loader import load_plain

HERE = Path(__file__).resolve().parent
PROGRAM = HERE.parent / "programs" / "unstable-ext"
FIXTURE = HERE / "fixtures" / "unstable_input_30.json"
TOP = 30

if shutil.which("cargo") is None:
    pytest.skip("needs cargo", allow_module_level=True)


def run(binary: str, *args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        ["cargo", "run", "--release", "--locked", "--bin", binary, "--", *args],
        cwd=PROGRAM,
        capture_output=True,
        text=True,
    )


@pytest.fixture(scope="module")
def tables(tmp_path_factory: pytest.TempPathFactory) -> Path:
    out = tmp_path_factory.mktemp("unstable")
    for name, lines in json.loads(FIXTURE.read_text("utf-8")).items():
        (out / f"{name}.csv").write_text("\n".join(lines) + "\n", "utf-16")
    done = run(
        "unstable-ext", str(TOP), "--compositions", "--moore", "--out", str(out)
    )
    assert done.returncode == 0, done.stderr
    match = ui.Match(ui.Ours(out, TOP), ui.Theirs(out, TOP))
    assert match.left_out == 0
    # at (18, 4) their relations leave two choices
    assert {len(i) for i in match.images.values()} == {1, 2}
    (out / "stable.csv").write_text("\n".join(ui.lines(match, TOP)) + "\n")
    return out


def toda() -> dict[tuple[int, int], int]:
    """The orders of the 2-primary parts of π_{n+s}(S^n), for s < 20."""
    table = next(
        t
        for t in load_plain(HERE.parent / "data/atlas.yaml")["tables"]
        if t["id"] == "toda_1962_unstable_tables"
    )
    out = {}
    for c in table["cells"]:
        n, i, value = c["target"]["n"], c["source"]["i"], c["value"]["plain"]
        if isinstance(n, int) and "Z" not in re.sub(r"Z/\d+", "", value):
            out[n, i - n] = sum(
                ((int(m[1]) & -int(m[1])).bit_length() - 1) * int(m[2] or 1)
                for m in re.finditer(r"Z/(\d+)\)?(?:\^(\d+))?", value)
            )
    return out


def test_the_orders_of_todas_groups(tables: Path) -> None:
    pages = tables / "pages.csv"
    done = run(
        "unstable-pages",
        str(TOP),
        *map(str, (tables, tables / "stable.csv", pages)),
    )
    assert done.returncode == 0, done.stdout + done.stderr
    ours = cp.read_ours(pages)
    most = cp.most(ours)
    known = {k: v for k, v in toda().items() if k[1] <= 18 and 2 <= k[0] <= TOP}
    assert len(known) > 150
    assert {
        k: (most[k], v) for k, v in known.items() if most.get(k, 0) != v
    } == {}
    # and not because nothing happens
    ranks = cp.our_ranks(ours)
    assert sum(bool(v) for (r, _), v in ranks.items() if r == 2) > 100
    assert sum(bool(v) for (r, _), v in ranks.items() if r == 3) > 10

    # a wrong stable differential contradicts the others: h_0 h_4 supports d_3
    text = (tables / "stable.csv").read_text().splitlines()
    wrong = [
        re.sub(r"^(S,15,2,\d+),3,3,3,[\d ]*,", r"\1,99,99,0,,", x) for x in text
    ]
    assert wrong != text
    (tables / "wrong.csv").write_text("\n".join(wrong) + "\n")
    done = run(
        "unstable-pages",
        str(TOP),
        *map(str, (tables, tables / "wrong.csv", pages)),
    )
    assert done.returncode == 1
    assert "CONTRADICTION" in done.stdout


def test_ranks_are_compared() -> None:
    life = cp.Life
    ours = cp.our_ranks(
        {
            (3, 9, 2): [life(2, 2, 99), life(99, 99, 99), life(2, 2, 99)],
            (3, 9, 3): [life(3, 99, 99)],
        }
    )
    assert ours[2, (3, 9, 2)] == 1
    assert ours[3, (3, 9, 2)] == 0
    assert ours[2, (3, 9, 3)] == 0
    assert ours[3, (3, 9, 3)] is None
    his: cp.Ranks = {(2, (3, 9, 2)): 0, (3, (3, 9, 3)): 1, (2, (3, 9, 3)): 0}
    counts, different, only_his = cp.compare(ours, his, 20)
    assert different == [(2, (3, 9, 2))]
    assert only_his == [(3, (3, 9, 3))]
    assert counts[2]["equal, 0"] == 1
