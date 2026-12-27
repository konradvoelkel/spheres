"""The orders of the stable stems 1 to 83, all primes together, against the On-Line Encyclopedia of Integer Sequences, A048648.

Compared on 2026-12-26 with the b-file of revision 48 (28 June 2026): 81 of the 83 terms agree. In the stems 70 and 71 the entry has twice our
order. It names the paper of Isaksen, Wang and Xu as its best reference, and both terms are the orders of the groups printed there, which
Burklund, Isaksen and Xu call incorrect (erratum `iwx_2023_stems_70_71`). So the agreement is not an independent check: the entry and the
atlas have sources in common.

The terms are not copied here: a digest stands for the 81 that agree. If this test fails, an order has changed in the atlas; compare with
https://oeis.org/A048648/b048648.txt anew.
"""

from __future__ import annotations

import hashlib
import math

from atlas import terms as T
from atlas.kinds import cell_key
from conftest import real_atlas, real_table

LAST = 83
DIFFER = {70: 512, 71: 282996080640}  # the terms of the entry
# sha256 of the lines "n a(n)", each with its newline, of the b-file without the two above
AGREE = "17c1709cdfc3dc718d787d3f85c8aa733eb455dde8cabe14b0ca57959377ea5f"


def orders() -> dict[int, int]:
    atlas, table = real_atlas(), real_table()
    out: dict[int, int] = {}
    for k in range(1, LAST + 1):
        value = atlas.group_value(
            table, "classical_stable", cell_key({}, {"k": k}), "integral"
        )
        assert value is not None, k
        nf = T.normalize(value["cand"].term, atlas.voc)
        assert nf.concrete and nf.integral and nf.rank == 0, k
        out[k] = math.prod(nf.torsion)
    return out


def test_the_orders_agree_with_the_encyclopedia_but_for_two() -> None:
    ours = orders()
    lines = "".join(f"{k} {n}\n" for k, n in ours.items() if k not in DIFFER)
    assert hashlib.sha256(lines.encode()).hexdigest() == AGREE
    assert {k: 2 * ours[k] for k in DIFFER} == DIFFER
