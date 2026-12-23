# Dinitz, Karzanov and Lomonosov 1976, in Lean

[![Lean Action CI](https://github.com/formal-network-science/lean4-dinitz1976/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/formal-network-science/lean4-dinitz1976/actions/workflows/lean_action_ci.yml)

A Lean 4 formalization of Efim A. Dinitz, Alexander V. Karzanov and Michael V. Lomonosov (1976), "On the
structure of the system of minimum edge cuts of a graph", in *Studies in Discrete Optimization* (A. A. Fridman,
ed.), Nauka, Moscow, 290–306, in Russian. The source is Karzanov's English translation,
<https://alexander-karzanov.net/ScannedOld/76_cactus_transl.pdf>. The repository belongs to the hub
[lean4-netsci-graph-theory](https://github.com/formal-network-science/lean4-netsci-graph-theory)
(Graph theory), in the collection rooted at
[lean4-netsci](https://github.com/formal-network-science/lean4-netsci).

A connected graph with positive edge weights can have many cuts of least weight. The paper shows that one
small graph represents all of them. It is a *plant*, a connected graph in which two distinct simple cycles share
at most one vertex, known today as a cactus. The vertices of the graph map to those of the plant, and the minimum cuts
of the graph are the inverse images of the cuts of the plant that remove one edge on no cycle, or two edges of one
cycle. It follows that the
vertices can be placed on a circle so that each minimum cut parts them into two arcs, and that a graph with
`n` vertices has at most `n(n − 1)/2` minimum cuts.

Every mathematical claim of the translation is stated and proved. Footnote 6 is false as
printed: it is proved in corrected form, and the printed form is refuted. The translation leaves out some of the paper's
proofs, and those here are the formalization's own.

## Status

| Part of the paper | Formalization |
| --- | --- |
| Section 1, pp. 1 and 2: plants, the main result, the theorems on circumference disposition and on the number of minimum cuts, footnote 3 | proved; the proofs that the translation lacks are the formalization's |
| Section 2, pp. 2 to 4: the system of p-cuts and its tree, footnote 5 | proved |
| Section 3, pp. 4 and 5: the lemma on a quadrangle, the theorem on crossing minimum cuts, the classes of the p-cuts, footnote 6 | proved; footnote 6 in corrected form (E7) |
| Section 4, pp. 5 and 6: the theorem on cycle | proved; gaps in the proof filled (E8) |
| Section 5, p. 6: the structural graph | proved |

The announced algorithm for the structural graph (p. 2) has no precise statement and is not formalized
([`REPORT.md`](docs/Dinitz1976/REPORT.md), Section 9).

## Main results

The theorems marked ★ are in the Challenge, [`palomar/Dinitz1976/Challenge.lean`](palomar/Dinitz1976/Challenge.lean).

| Paper | Lean | Statement |
| --- | --- | --- |
| Main result, p. 2 | [`main_result`](Dinitz1976/Structural/Main.lean#L241) ★ | for the minimum cuts of a connected graph `G` with positive weights there are a plant `Γ` and a map `φ` from the vertices of `G` to those of `Γ`: `φ` identifies the vertices that no minimum cut separates, and maps the set of proper cuts of `Γ` onto the set of minimum cuts of `G` |
| p. 1 | [`IsPlant.minCuts_eq`](Dinitz1976/Plants.lean#L520), [`IsPlant.minWeight_eq`](Dinitz1976/Plants.lean#L502) ([`cPlant_cuts`](palomar/Dinitz1976/Challenge.lean#L170) ★) | with the weight `ĉ` on the edges on no cycle and `ĉ/2` on the others, the minimum cuts of a plant are its proper cuts, and have the weight `ĉ` |
| p. 2 | [`main_result_almost_injective`](Dinitz1976/Structural/Main.lean#L251) | the plant can be chosen so that each t-cut comes from exactly one of its proper cuts and each p-cut from at most three |
| Circumference disposition, p. 2 | [`circumference`](Dinitz1976/Circumference.lean#L78) ★ | the vertices can be placed at distinct points of a circle so that the sides of each minimum cut are the vertices on the two arcs between two points |
| Number of minimum cuts, p. 2 | [`number_le`](Dinitz1976/Number.lean#L81) ★, [`number_weightedCycle`](Dinitz1976/Number.lean#L134) ★ | there are at most `n(n − 1)/2` minimum cuts, and a cycle with equal weights has that many |
| Footnote 3, p. 2 | [`number_eq_iff`](Dinitz1976/Number.lean#L402) ★ | the graphs that attain the bound are those that become such a cycle when parallel edges are merged |
| System of p-cuts, p. 2 | [`pcuts_structure`](Dinitz1976/Parallel/Construction.lean#L175) ★, [`constructedTree_isTree`](Dinitz1976/Parallel/Construction.lean#L123) | the minimum cuts parallel to every other minimum cut are represented, one to one, by the edges of a tree |
| Footnote 5, p. 2 | [`IsParallelSystem.exists_tree`](Dinitz1976/Parallel/Tree.lean#L304) | the same for every finite system of parallel partitions of a set |
| Lemma on a quadrangle, p. 4 | [`quadrangle`](Dinitz1976/Quadrangle.lean#L19) ★ | two transversal minimum cuts part the vertices into four sets: consecutive ones are joined by the weight `ĉ/2` and opposite ones by none, and each is a side of a minimum cut |
| Crossing minimum cuts, p. 4 | [`crossing`](Dinitz1976/Quadrangle.lean#L127) ★ | if `X` and `Y` are sides of minimum cuts, and `X ∩ Y` and `X̄ ∩ Ȳ` are not empty, then `X ∩ Y` is a side of a minimum cut |
| Classes of the p-cuts, p. 4 | [`isCutClass_pCut_iff`](Dinitz1976/Quadrangle.lean#L225) ([`classes`](palomar/Dinitz1976/Challenge.lean#L242) ★) | the vertices that a minimum cut separates are separated by a p-cut |
| Footnote 6, p. 4 | [`IsCrossingSystem.exists_plant`](Dinitz1976/Systems.lean#L526), [`Represents.opposite_notMem`](Dinitz1976/Systems.lean#L593), [`fn6_false`](Dinitz1976/Systems.lean#L634) | a system of partitions of a finite set with the property of the previous theorem is represented by a plant when, and only when, the two unions of opposite corners of two transversal partitions never form a partition of the system |
| Theorem on cycle, p. 5 | [`cycle_theorem`](Dinitz1976/Cycle/Theorem.lean#L92), [`cycle_remark`](Dinitz1976/Cycle/Theorem.lean#L157) | the graph `G_S` of a bundle with an internal t-cut is a cycle with equal weights, and its t-cuts are the cuts that part it into two connected parts with two vertices or more each |
| Structural graph, p. 6 | [`structuralGraphOf_isPlant`](Dinitz1976/Structural/Main.lean#L105), [`structuralGraphOf_represents`](Dinitz1976/Structural/Main.lean#L127) | the graph constructed in Section 5 is a plant that represents the minimum cuts |

Every claim of the paper with its Lean name and its dependencies is in
[`REPORT.md`](docs/Dinitz1976/REPORT.md), Section 8.

The main result is the existence of the cactus representation of the minimum cuts. Usual formulations let the
cactus have parallel edges, that is, cycles with two edges. Here, as in the paper's construction, the plant is a simple graph, and each of
its cycles has three edges or more.

## What the audit found

| | Finding |
| --- | --- |
| E7 | Footnote 6 is false as printed: all the partitions of a set of four elements into two nonempty sets satisfy its assumption, and no plant represents them. It holds with one more condition, which is also necessary, and which minimum cuts satisfy |
| E6 | The theorem on crossing minimum cuts is false as printed, by a misprint: its hypothesis has `Ȳ ∩ Ȳ` for `X̄ ∩ Ȳ` |
| E1 | When a cut with an empty side counts as a cut of infinite weight, the bound `n(n − 1)/2` fails for a graph with one vertex |
| E8 | The proof of the theorem on cycle starts from an arbitrary pair of t-cuts, where the two must be transversal, and leaves other facts unsaid |
| E4, E5 | The paper does not show that the graph `Δ` of p. 3 is a tree, and does not say why a t-cut has neighboring p-cuts, nor why there is a p-cut at all, which the least weight of `Δ` needs |

The full list is in [`REPORT.md`](docs/Dinitz1976/REPORT.md), Sections 3 to 5. The formal proofs follow the
arguments that the translation gives; the claims for which it gives none are listed, with the arguments used, in
Section 7.

## Trust

- `lake build` succeeds. The only `sorry`s are the Challenge's, by design, and there is no `axiom`.
- [`scripts/Audit.lean`](scripts/Audit.lean) checks that every declaration of the library, and of the libraries
  it requires, depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).
- [`scripts/route_check.py`](scripts/route_check.py) checks that each proof uses the results that the
  paper's proof uses; the differences, with their reasons, are in
  [`route_differences.tsv`](docs/Dinitz1976/route_differences.tsv).
- Comparator accepts the Solution against the Challenge, with Lean's kernel and with NanoDa.
- The statements, the proofs, the findings and the account of the literature were checked against the translation
  and against the sources by AI reviewers other than their writer. No person has reviewed the proofs.

## Dependencies

| Library | Provides |
| --- | --- |
| Mathlib | graphs, walks, trees and connected components; finite sums; the circle |
| [lean4-netsci](https://github.com/formal-network-science/lean4-netsci) (`NetworkScience`), [lean4-netsci-graph-theory](https://github.com/formal-network-science/lean4-netsci-graph-theory) (`NetSciGraphTheory`) | the libraries of the collection and of the hub, which every paper of the hub requires; no proof here uses them |

## Palomar

The submission is in [`palomar/Dinitz1976/`](palomar/Dinitz1976):
[`Challenge.lean`](palomar/Dinitz1976/Challenge.lean) states the theorems of record, with definitions
that rest on Mathlib only, [`Solution.lean`](palomar/Dinitz1976/Solution.lean) proves them from the library, and
[`comparator.json`](palomar/Dinitz1976/comparator.json) configures Comparator. To run it:

```sh
lake env lake comparator --config=palomar/Dinitz1976/comparator.json
```

## Building

```sh
lake exe cache get
lake build
```

Lean and Mathlib `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain),
[`lake-manifest.json`](lake-manifest.json)).

## Layout

| Path | Contents |
| --- | --- |
| [`Dinitz1976/`](Dinitz1976) | the paper's library: `Defs` (the definitions of the Challenge), `Cuts`, `Plants`, `Parallel` (Section 2), `Quadrangle` and `Internal` (Section 3), `Cycle` (Section 4), `Structural` (Section 5), `Circumference`, `Number`, `Systems` (footnote 6) |
| [`Dinitz1976/Basic/`](Dinitz1976/Basic) | general facts on simple graphs, in Mathlib's namespaces |
| [`Dinitz1976/External/`](Dinitz1976/External) | the place of cited results; the paper cites none |
| [`palomar/Dinitz1976/`](palomar/Dinitz1976) | the Palomar submission |
| [`docs/Dinitz1976/`](docs/Dinitz1976) | the report, the credits, the routes |
| [`scripts/`](scripts) | the audit, the route check and the checks of the documentation |

## Related work and credits

- The paper in the literature, with the later proofs and algorithms: [`REPORT.md`](docs/Dinitz1976/REPORT.md),
  Section 10; what could come next: Section 11.
- The formalization was written by Claude Code (Claude Opus 5.6) at the request of The-Anh Vu-Le, who maintains
  it, with the [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill:
  [`CREDITS.md`](docs/Dinitz1976/CREDITS.md).

## License

Apache-2.0: [LICENSE](LICENSE).
