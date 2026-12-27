"""Table `exact_orders_stems_34_50`: each order lies in Baer's range, and with all
other orders of the atlas it fits into the EHP sequences.

The proof of an order needs differentials (see the entry); here only its
consequences are tested, by counting: e(B) <= e(A) + e(C) for A -> B -> C exact at B.
"""

from collections.abc import Iterator

from conftest import real_plain
from test_integral_assembly import group, values

Cell = tuple[int, int]  # (n, s): pi_{n+s}(S^n)
Range = tuple[int, int]


def table(name: str) -> dict[Cell, Range]:
    found = next(t for t in real_plain()["tables"] if t["id"] == name)
    out = {}
    for c in found["cells"]:
        n, order = c["target"]["n"], c["value"]["bounds"]["order"]
        out[n, c["source"]["i"] - n] = order["log_min"], order["log_max"]
    return out


def length(plain: str) -> int | None:
    rank, torsion = group(plain)
    if rank:
        return None
    return sum(
        (q.bit_length() - 1) * e for q, e in torsion.items() if q % 2 == 0
    )


def known() -> dict[Cell, Range]:
    """The exponents of the 2-primary orders that the atlas has, exact or not."""
    out = table("baer_orders_stems_33_50")
    out |= table("baer_orders_narrowed_stems_36_50")
    for (n, s, p), plain in values().items():
        if p in (None, 2) and (e := length(min(plain))) is not None:
            out[n, s] = e, e
    return out


def triples() -> Iterator[tuple[Cell, Cell, Cell]]:
    for s in range(20, 51):
        for n in range(2, s + 2):
            ends = (
                (n, s),
                (n + 1, s),
                (2 * n + 1, s - n),
                (n, s - 1),
                (n + 1, s - 1),
            )
            yield from zip(ends, ends[1:], ends[2:], strict=False)


def look_up(orders: dict[Cell, Range], cell: Cell) -> Range | None:
    n, s = cell
    if s < 0:
        return 0, 0
    return orders.get((min(n, s + 2), s))


def misfits(orders: dict[Cell, Range]) -> set[tuple[Cell, Cell, Cell]]:
    out = set()
    for abc in triples():
        a, b, c = (look_up(orders, x) for x in abc)
        if a and b and c and b[0] > a[1] + c[1]:
            out.add(abc)
    return out


def test_the_orders_fit_together() -> None:
    exact = table("exact_orders_stems_34_50")
    baer = table("baer_orders_stems_33_50")
    orders = known()
    for cell, (low, high) in exact.items():
        assert low == high
        assert baer[cell][0] <= low <= baer[cell][1]
        assert baer[cell][0] < baer[cell][1]
        assert orders[cell] == baer[cell]
    orders |= exact
    assert not misfits(orders)
    # the count sees something: one more or one less is often impossible
    seen = {
        cell
        for cell, (e, _) in exact.items()
        for other in (e - 1, e + 1)
        if misfits(orders | {cell: (other, other)})
    }
    assert 2 * len(seen) > len(exact)
