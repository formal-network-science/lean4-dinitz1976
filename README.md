# Dinitz, Karzanov and Lomonosov 1976, in Lean

[![Lean Action CI](https://github.com/formal-network-science/lean4-dinitz1976/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/formal-network-science/lean4-dinitz1976/actions/workflows/lean_action_ci.yml)

A Lean 4 formalization of Efim A. Dinitz, Alexander V. Karzanov and Michael V. Lomonosov (1976), "On the structure of
the system of minimum edge cuts of a graph" (О структуре системы минимальных реберных разрезов графа), in *Studies in
Discrete Optimization* (A. A. Fridman, ed.), Nauka, Moscow, 290–306, in Russian: the original, a scan,
<https://alexander-karzanov.net/ScannedOld/76_syst-min-cuts_001.pdf>, and Karzanov's English translation of its first five
sections, <https://alexander-karzanov.net/ScannedOld/76_cactus_transl.pdf>. The repository belongs to the hub
[lean4-netsci-graph-theory](https://github.com/formal-network-science/lean4-netsci-graph-theory) (Graph theory), in the
collection rooted at [lean4-netsci](https://github.com/formal-network-science/lean4-netsci).

A connected graph with positive edge weights can have many cuts of least weight. The paper shows that one small graph
represents all of them. It is a *plant*, a connected graph in which two distinct simple cycles share at most one vertex,
known today as a cactus. The vertices of the graph map to those of the plant, and the minimum cuts of the graph are the
inverse images of the cuts of the plant that remove one edge on no cycle, or two edges of one cycle. It follows that the
vertices can be placed on a circle so that each minimum cut parts them into two arcs, and that a graph with `n` vertices
has at most `n(n − 1)/2` minimum cuts.

Every mathematical claim of the original is stated and proved, by the original's argument where it gives one, its
plane topology included: a plant is planar (by the Pontryagin–Kuratowski theorem, for plants), it has a drawing with
nothing inside its cycles, and the boundary of the thickened drawing parts along each proper cut into two arcs. That
topology is in the package [PlaneGraphs](https://github.com/vltanh/lean4-plane-graphs).

The theorem on crossing minimum cuts and the uniqueness of the bundle of a vertex are false as printed, and the printed
forms are refuted. Footnote 3 assumes that theorem for a system of partitions, and is refuted with the theorem in its
corrected form. All three are proved in their closest correct form.

## Status

| Part of the paper | Formalization |
| --- | --- |
| Section 1, pp. 290–292: plants, the main result, the theorems on circumference disposition and on the number of minimum cuts, footnote 1 | proved |
| Section 2, pp. 292–296: the system of p-cuts and its tree, footnote 2 | proved; the bundle of a vertex in corrected form (E2) |
| Section 3, pp. 296–298: the lemma on a quadrangle, the theorem on crossing minimum cuts, the classes of the p-cuts, footnote 3 | proved; the theorem on crossing minimum cuts and footnote 3 in corrected form (E5, E6) |
| Section 4, pp. 298–301: the theorem on cycle | proved; gaps in the proof filled (E7) |
| Section 5, pp. 301–302: the structural graphs `Γ'` and `Γ` | proved |
| Section 6, pp. 302–303: the cuts of `Γ`, the proof of the main result | proved |
| Section 7, pp. 303–306: the proof of the theorem on circumference disposition | proved, with the plane topology in PlaneGraphs |

The announced algorithm for the structural graph (p. 292) has no precise statement and is not formalized
([`REPORT.md`](docs/Dinitz1976/REPORT.md), Section 9).

## Main results

The theorems marked ★ are in the Challenge, [`palomar/Dinitz1976/Challenge.lean`](palomar/Dinitz1976/Challenge.lean).

| Paper | Lean | Statement |
| --- | --- | --- |
| Main result, p. 291 | [`main_result`](Dinitz1976/Structural/Main.lean#L495) ★ | for the minimum cuts of a connected graph `G` with positive weights there are a plant `Γ` and a map `φ` from the vertices of `G` to those of `Γ`: `φ` identifies the vertices that no minimum cut separates, and maps the set of proper cuts of `Γ` onto the set of minimum cuts of `G` |
| p. 291 | [`IsPlant.minCuts_eq`](Dinitz1976/Plants.lean#L521), [`IsPlant.minWeight_eq`](Dinitz1976/Plants.lean#L503) ([`cPlant_cuts`](palomar/Dinitz1976/Challenge.lean#L173) ★) | with the weight `c` on the edges on no cycle and `c/2` on the others, the minimum cuts of a plant are its proper cuts, and have the weight `c` |
| p. 291 | [`main_result_almost_injective`](Dinitz1976/Structural/Main.lean#L504) | the plant can be chosen so that each t-cut comes from exactly one of its proper cuts and each p-cut from at most two |
| Circumference disposition, p. 292 | [`circumference`](Dinitz1976/Circumference.lean#L166) ★ | the vertices can be placed at distinct points of a circle so that the sides of each minimum cut are the vertices on the two arcs between two points |
| Number of minimum cuts, p. 292 | [`number_le`](Dinitz1976/Number.lean#L174) ★, [`number_weightedCycle`](Dinitz1976/Number.lean#L227) ★ | there are at most `n(n − 1)/2` minimum cuts, and a cycle with equal weights has that many |
| Footnote 1, p. 292 | [`number_eq_iff`](Dinitz1976/Number.lean#L497) ★ | the graphs that attain the bound are those that become such a cycle when loops are ignored and parallel edges are merged, their weights added; a single vertex and two joined vertices count as cycles |
| System of p-cuts, p. 293 | [`pcuts_structure`](Dinitz1976/Parallel/Construction.lean#L175) ★, [`constructedTree_isTree`](Dinitz1976/Parallel/Construction.lean#L123) | the minimum cuts parallel to every other minimum cut are represented, one to one, by the edges of a tree |
| Footnote 2, p. 293 | [`IsParallelSystem.exists_tree`](Dinitz1976/Parallel/Tree.lean#L304) | the same for every finite system of parallel partitions of a set |
| Lemma on a quadrangle, p. 297 | [`quadrangle`](Dinitz1976/Quadrangle.lean#L19) ★ | two transversal minimum cuts part the vertices into four sets: consecutive ones are joined by the weight `c/2` and opposite ones by none, and each is a side of a minimum cut |
| Crossing minimum cuts, p. 297 | [`crossing`](Dinitz1976/Quadrangle.lean#L130) ★ | if `X` and `Y` are sides of minimum cuts, and `X ∩ Y` and `X̄ ∩ Ȳ` are not empty, then `X ∩ Y` is a side of a minimum cut |
| Classes of the p-cuts, p. 298 | [`isCutClass_pCut_iff`](Dinitz1976/Quadrangle.lean#L327) ([`classes`](palomar/Dinitz1976/Challenge.lean#L245) ★) | the vertices that a minimum cut separates are separated by a p-cut |
| Footnote 3, p. 297 | [`IsCrossingSystem.exists_plant`](Dinitz1976/Systems.lean#L531), [`Represents.opposite_notMem`](Dinitz1976/Systems.lean#L598), [`fn3_false`](Dinitz1976/Systems.lean#L642) | a system of partitions of a finite set with the property of the theorem on crossing minimum cuts, in its corrected form, is represented by a plant when, and only when, the two unions of opposite corners of two transversal partitions never form a partition of the system |
| Theorem on cycle, p. 299 | [`cycle_theorem`](Dinitz1976/Cycle/Theorem.lean#L92), [`cycle_remark`](Dinitz1976/Cycle/Theorem.lean#L157) | the graph `G_S` of a bundle with an internal t-cut is a cycle with equal weights, and its t-cuts are the cuts that part it into two connected parts with two vertices or more each |
| Structural graph, pp. 301–303 | [`gammaOf_isPlant`](Dinitz1976/Structural/Main.lean#L253), [`gammaOf_represents`](Dinitz1976/Structural/Main.lean#L312), [`gammaOf_pCuts_tCuts`](Dinitz1976/Structural/PCuts.lean#L25) | the contraction `Γ` of the graph `Γ'` of Section 5 is a plant that represents the minimum cuts, and `φ*` maps its p-cuts and t-cuts onto those of `G` |
| Section 7, pp. 303–306 | [`IsPlant.nonempty_planeDrawing`](Dinitz1976/Circumference/Planar.lean#L52), [`IsPlant.exists_isRegular`](Dinitz1976/Circumference/Regular.lean#L387), [`IsPlant.thick`](Dinitz1976/Circumference/Thick.lean#L165), [`IsPlant.cut_parts`](Dinitz1976/Circumference/CutParts.lean#L400), [`IsPlant.circumference`](Dinitz1976/Circumference/Pick.lean#L41), [`circumference_of_plants`](Dinitz1976/Circumference/Reduction.lean#L51) | a plant is planar and has a drawing with nothing inside its cycles; the thickened drawing is bounded by a simple closed curve that every proper cut parts into two arcs; hence the theorem for plants, and for every graph |

Every claim of the paper with its Lean name and its dependencies is in [`REPORT.md`](docs/Dinitz1976/REPORT.md), Section 8.

## What the audit found

| | Finding |
| --- | --- |
| E5 | The theorem on crossing minimum cuts is false as printed: it assumes only `X ∩ Y ≠ ∅` and concludes for `X ∪ Y`; the closest correct form adds `X̄ ∩ Ȳ ≠ ∅` and has `X ∩ Y` |
| E6 | Footnote 3 assumes the theorem on crossing minimum cuts for a system of partitions. With the corrected theorem (E5) it is false: all the partitions of a set of four elements into two nonempty sets satisfy its assumption, and no plant represents them. It holds with one more condition, which is also necessary, and which minimum cuts satisfy. This example does not satisfy the assumption as printed, which only a system with at most one partition does |
| E2 | The rule for the bundle of a vertex is empty for a bundle with one cut, so a vertex can lie in several bundles; the translation's added rule repairs it |
| E1 | When a cut with an empty side counts as a cut of infinite weight, the bound `n(n − 1)/2` fails for a graph with one vertex |
| E3, E4, E7 to E9 | Gaps: `Δ` being a tree, the p-cuts that neighbor a t-cut, steps of the theorem on cycle, the contraction to `Γ` and Section 6, and the plane topology of Section 7 |

The full list, with the misprints of the original and the differences of the translation, is in
[`REPORT.md`](docs/Dinitz1976/REPORT.md), Sections 3 to 5. The formal proofs follow the original's, except at the steps listed with
their reasons in its Section 7.

## Trust

- `lake build` succeeds. The only `sorry`s are the Challenge's, by design, and there is no `axiom`.
- [`scripts/Audit.lean`](scripts/Audit.lean) checks that every declaration of the library, and of the libraries it requires,
  depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).
- [`scripts/route_check.py`](scripts/route_check.py) checks that each proof uses the results that the paper's proof uses;
  the differences, with their reasons, are in [`route_differences.tsv`](docs/Dinitz1976/route_differences.tsv).
- Comparator accepts the Solution against the Challenge, with Lean's kernel and with NanoDa.
- The statements, the proofs, the findings and the account of the literature were checked against the original and against
  the sources by AI reviewers other than their writers. No person has reviewed the proofs.

## Dependencies

| Library | Provides |
| --- | --- |
| Mathlib | graphs, walks, trees and connected components; finite sums; the circle; segments and arguments in `ℂ` |
| [lean4-plane-graphs](https://github.com/vltanh/lean4-plane-graphs) (`PlaneGraphs`) | straight-line plane drawings, the Jordan curve theorem for their cycles, regular drawings of cactus graphs, the outer face walk, the contour of a drawing and its cross-cuts |
| [lean4-continuum-theory](https://github.com/vltanh/lean4-continuum-theory) (`ContinuumTheory`) | the Jordan curve theorem and the theorem on theta curves, through PlaneGraphs |
| [lean4-netsci](https://github.com/formal-network-science/lean4-netsci) (`NetworkScience`), [lean4-netsci-graph-theory](https://github.com/formal-network-science/lean4-netsci-graph-theory) (`NetSciGraphTheory`) | the libraries of the collection and of the hub, which every paper of the hub requires |

## Palomar

The submission is in [`palomar/Dinitz1976/`](palomar/Dinitz1976): [`Challenge.lean`](palomar/Dinitz1976/Challenge.lean)
states the theorems of record, with definitions that rest on Mathlib only, [`Solution.lean`](palomar/Dinitz1976/Solution.lean)
proves them from the library, and [`comparator.json`](palomar/Dinitz1976/comparator.json) configures Comparator. To run it:

```sh
lake env lake comparator --config=palomar/Dinitz1976/comparator.json
```

## Building

```sh
lake exe cache get
lake build
```

Lean and Mathlib `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain), [`lake-manifest.json`](lake-manifest.json)).

## Layout

| Path | Contents |
| --- | --- |
| [`Dinitz1976/`](Dinitz1976) | the paper's library: `Defs` (the definitions of the Challenge), `Cuts`, `Plants`, `Parallel` (Section 2), `Quadrangle` and `Internal` (Section 3), `Cycle` (Section 4), `Structural` and `Contraction` (Sections 5 and 6), `Circumference` (Section 7), `Number`, `Systems` (footnote 3) |
| [`Dinitz1976/Basic/`](Dinitz1976/Basic) | general facts on simple graphs and on the circle, in Mathlib's namespaces |
| [`Dinitz1976/External/`](Dinitz1976/External) | the cited Pontryagin–Kuratowski theorem, in the case the paper uses |
| [`palomar/Dinitz1976/`](palomar/Dinitz1976) | the Palomar submission |
| [`docs/Dinitz1976/`](docs/Dinitz1976) | the report, the credits, the routes |
| [`scripts/`](scripts) | the audit, the route check and the checks of the documentation |

## Related work and credits

- The paper in the literature: the earlier bounds of Lomonosov and Polesskii (1972) and of Bixby (1975), later proofs and
  generalizations, the algorithms that construct the cactus, and the Lean formalizations of parts of the paper elsewhere:
  [`REPORT.md`](docs/Dinitz1976/REPORT.md), Section 10; what could come next: Section 11.
- The formalization was written by Claude Code (Claude Opus 5.6 and Claude Opus 5.5) at the request of The-Anh Vu-Le, who
  maintains it, with the [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill:
  [`CREDITS.md`](docs/Dinitz1976/CREDITS.md).

## License

Apache-2.0: [LICENSE](LICENSE).
