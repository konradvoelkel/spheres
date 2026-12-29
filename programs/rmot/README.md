# rmot

Ext over the $\mathbb{R}$-motivic Steenrod algebra at the prime 2: a minimal resolution, the $\rho$-Bockstein differentials and all products of the algebra generators. The algorithm is that of `scripts/tables/ext_motivic_r.py` and `ext_motivic_r_products.py`, in the same order, so both choose the same generators and their results can be compared line by line. No code is taken from `cmot`.

```bash
cargo run --release -- table 45 13              # data/ext/motivic-r-2.json, byte for byte
cargo run --release -- resolution 45            # the generators with their boundaries
cargo run --release -- products 45 39 16 12     # Ext to stem + filtration 39, coweights to 12
```

The arguments of `products` are: stem + filtration of the resolution, stem + filtration of the classes, the last filtration and the last coweight. `tests/test_rmot.py` compares all three outputs with the Python scripts. One thread; no dependencies.

The differentials of the Adams spectral sequence over $\mathbb{R}$ and the groups are not in it: they are in `ext_motivic_r_adams.py` and `ext_motivic_r_groups.py`, which do not read its output yet.
