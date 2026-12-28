"""The reader of our own unstable pages, on tables made up for the purpose."""

from pathlib import Path

from unstable_own import OwnPages

HEAD = "sphere,stem,filtration,class,life,end,hit,cells\n"
FILES = ("E", "H", "P", "compositions")


def pages(folder: Path, *rows: str) -> OwnPages:
    # the last row makes the range large enough for every differential
    text = HEAD + "".join(f"{x}\n" for x in (*rows, "9,30,30,1,9,99,99,"))
    (folder / "pages.csv").write_text(text)
    for name in FILES:
        (folder / f"{name}.csv").write_text("header\n")
    return OwnPages(folder)


def test_a_target_that_is_0_on_its_page_is_no_target(tmp_path: Path) -> None:
    # d3 kills the class of filtration 9; so d7 of filtration 2 is 0
    p = pages(
        tmp_path,
        "5,20,2,1,7,99,99,7:0 1;",
        "5,20,6,1,3,3,99,3:1;",
        "5,19,9,1,99,99,3,",
    )
    assert p.boundaries[5, 19, 9] == [1]
    assert not p.sources
    assert p.last.keys() >= {(5, 20, 2)}
    assert (5, 19, 9) not in p.last
    assert (5, 20, 6) not in p.last


def test_a_target_hit_on_a_later_page_stays_a_target(tmp_path: Path) -> None:
    p = pages(
        tmp_path,
        "5,20,2,1,7,99,99,7:0 1;",
        "5,20,1,1,8,8,99,8:1;",
        "5,19,9,1,99,99,8,",
    )
    assert p.sources == {((5, 20, 2), 0): {(5, 19, 9): [1]}}


def test_an_open_differential_keeps_source_and_target(tmp_path: Path) -> None:
    p = pages(tmp_path, "5,20,2,1,4,99,99,4:0 1;", "5,19,6,1,9,99,99,")
    assert p.sources == {((5, 20, 2), 0): {(5, 19, 6): [1]}}
    assert p.open == {(5, 20), (5, 19)}
    assert p.last[5, 20, 2] == p.last[5, 19, 6] == [1]


def test_a_known_rank_with_an_unknown_kernel(tmp_path: Path) -> None:
    # one of the classes 1, 2 and 3 survives, and it is not known which
    p = pages(
        tmp_path,
        *(f"5,20,2,{v},4,99,99,4:0 1;" for v in (1, 2, 3)),
        "5,19,6,1,99,99,4,",
    )
    assert p.boundaries[5, 19, 6] == [1]
    assert (5, 20, 2) in p.kernels | {x for x, _ in p.sources}


def test_a_class_that_may_be_hit_is_named(tmp_path: Path) -> None:
    # it dies by d3 or by d4
    p = pages(
        tmp_path,
        "5,20,2,1,3,4,99,3:0 1;4:0 1;",
        "5,19,5,1,9,99,99,",
        "5,19,6,1,9,99,99,",
    )
    assert p.perhaps_hit == {(5, 19, 5), (5, 19, 6)}
    assert p.open == {(5, 19)}
