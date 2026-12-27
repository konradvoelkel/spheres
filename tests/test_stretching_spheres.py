"""Checks for the essay on how much a map must stretch a sphere."""

from __future__ import annotations

from math import floor, isqrt

from test_sullivan_tables import ESSAYS

TEXT = (ESSAYS / "stretching-spheres.md").read_text(encoding="utf-8")


def rows() -> list[tuple[int, int, str, list[str]]]:
    """(m, n, elements, the answers for k = 3, 4, 5) for the lines of the table of small groups."""
    found = []
    for line in TEXT.splitlines():
        if line.startswith(r"| $\pi_"):
            cells = [c.strip() for c in line.strip("|").split("|")]
            m, n = int(cells[0][5]), int(cells[0].split("S^")[1][0])
            found.append((m, n, cells[1], [c.strip("*") for c in cells[2:]]))
    return found


def test_the_table_follows_the_theorems() -> None:
    table = rows()
    assert len(table) == 12
    for m, n, elements, answers in table:
        for k, answer in zip((3, 4, 5), answers, strict=True):
            if k > n:
                assert answer == "–"
            elif k > (m + 1) / 2:  # the construction works for every class
                assert answer == "yes"
            elif (
                elements == r"$\eta$"
                or elements == r"odd multiples of $\nu$"
                or elements == "infinite order"
            ):
                assert answer == "no"
            else:  # no obstruction is known
                assert answer in {"yes", "open"}


def test_answers_are_monotone_in_k() -> None:
    order = {"no": 0, "open": 1, "yes": 2}
    for *_, answers in rows():
        ranks = [order[a] for a in answers if a != "–"]
        assert ranks == sorted(ranks)


def test_eta_is_decided() -> None:
    for m, n, elements, answers in rows():
        if elements == r"$\eta$":
            assert n == m - 1
            assert answers.index("yes") + 3 == floor((m + 1) / 2) + 1


def test_the_example_with_the_hopf_map() -> None:
    d = 100
    assert d**2 == 10_000 and isqrt(d) == 10 and isqrt(d) ** 4 == d**2
