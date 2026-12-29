# unstable-check

A second computation of the few products and maps in the unstable $E_2$ page at 2 on which `research/unstable-groups-plan.md` §24 rests. It shares no code with `programs/unstable-ext`: admissible (Adem) basis, one minimal resolution for each sphere asked for, chain maps for suspensions and compositions.

```bash
cargo run --release     # 2 minutes on one thread, 0.1 GB; stops at the first claim that fails
```

The claims are in `src/claims.rs`, and none depends on a choice of basis. It computes no differentials.
