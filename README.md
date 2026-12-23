# Dinitz, Karzanov, Lomonosov 1976, in Lean

A Lean 4 formalization, in progress, of Dinitz, Karzanov, Lomonosov (1976), "On the structure of a family of minimum weighted cuts in a graph", <https://alexander-karzanov.net/ScannedOld/76_cactus_transl.pdf>.

This paper belongs to the hub [lean4-netsci-graph-theory](https://github.com/formal-network-science/lean4-netsci-graph-theory) (Graph theory), in the collection rooted at
[lean4-netsci](https://github.com/formal-network-science/lean4-netsci).

This page is rewritten when the formalization is done.

## Building

```sh
lake exe cache get
lake build
```

Lean and Mathlib `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain),
[`lake-manifest.json`](lake-manifest.json)).

## License

Apache-2.0: [LICENSE](LICENSE).
