"""Table `unstable_orders_stems_51_56`: its cells are those of
proofs/unstable-orders-51-56.csv, and with the other orders of the atlas they fit
into the EHP sequences. That they hold is not tested here."""

import csv
from pathlib import Path

from test_exact_orders import known, look_up, table

ROOT = Path(__file__).resolve().parents[1]


def test_the_cells_are_those_of_the_program() -> None:
    path = ROOT / "proofs" / "unstable-orders-51-56.csv"
    with path.open(encoding="utf-8") as file:
        rows = {
            (int(r["sphere"]), int(r["stem"])): (
                int(r["log2_order_min"]),
                int(r["log2_order_max"]),
            )
            for r in csv.DictReader(file)
        }
    cells = table("unstable_orders_stems_51_56")
    assert len(cells) == 205
    assert sum(low == high for low, high in cells.values()) == 108
    assert all(rows[c] == x for c, x in cells.items())


def test_the_orders_fit_together() -> None:
    orders = known() | table("unstable_orders_stems_51_56")
    for s in range(51, 57):
        for n in range(2, s + 2):
            ends = [
                look_up(orders, c)
                for c in (
                    (n, s),
                    (n + 1, s),
                    (2 * n + 1, s - n),
                    (n, s - 1),
                    (n + 1, s - 1),
                )
            ]
            for a, b, c in zip(ends, ends[1:], ends[2:], strict=False):
                if a and b and c:
                    assert b[0] <= a[1] + c[1], (n, s, a, b, c)
