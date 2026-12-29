# rmot

Ext over the $\mathbb{R}$-motivic Steenrod algebra at the prime 2: a minimal resolution, the $\rho$-Bockstein differentials and all products of the algebra generators. The algorithm is that of `scripts/tables/ext_motivic_r.py` and `ext_motivic_r_products.py`, in the same order, so both choose the same generators and their results can be compared line by line. No code is taken from `cmot`.

```bash
cargo run --release -- table 45 13              # data/ext/motivic-r-2.json, byte for byte
cargo run --release -- resolution 45            # the generators with their boundaries
cargo run --release -- products 45 39 16 12     # Ext to stem + filtration 39, coweights to 12
```

The arguments of `products` are: stem + filtration of the resolution, stem + filtration of the classes, the last filtration and the last coweight. `tests/test_rmot.py` compares all three outputs with the Python scripts. One thread; no dependencies.

The differentials of the Adams spectral sequence over $\mathbb{R}$ and the groups are not in it: they are in `ext_motivic_r_adams.py` and `ext_motivic_r_groups.py`; `ext_motivic_r_long.py` runs them on the output of `products` and `table`, which `ext_motivic_r_read.py` reads.

## Cost

`products TOP TOTAL LAST 12`, measured on 29 December 2026 on an AMD Ryzen 7 5700X, one thread, **while other computations loaded the machine** (load about 25); idle it should be faster.

| TOTAL | TOP | LAST | time | memory |
|---|---|---|---|---|
| 40 | 46 | 17 | 6 s | 0.1 GB |
| 45 | 51 | 19 | 14 s | 0.2 GB |
| 50 | 56 | 21 | 50 s | 0.3 GB |
| 55 | 61 | 23 | 124 s | 0.6 GB |

Extrapolated, not measured: TOTAL 65 about 10 minutes and 2.5 GB, TOTAL 70 about half an hour and 5 GB.

TOTAL 65 (`products 71 65 30 12`), measured the same day on the same machine under load: 4 minutes and 2.5 GB.

For Milnor–Witt degree 11: in our table over $\mathbb{C}$ all classes of the coweights 10 to 12 beyond stem 34 lie on $h_1$-towers, and the stems to 36 need stem + filtration about 65 (from the $\rho$-Bockstein differentials to 61).

At a larger range the products and classes of the smaller one come out the same, but for the representatives of six classes in stem 0, filtrations 13 to 16, which get one more term there. No group of the atlas is in stem 0 of these tables.
