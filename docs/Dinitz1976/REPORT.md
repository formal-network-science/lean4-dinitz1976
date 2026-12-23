# Audit of the paper and the formalization

Paper: E. A. Dinitz, A. V. Karzanov and M. V. Lomonosov, *On the structure of the system of minimum edge
cuts of a graph* (О структуре системы минимальных реберных разрезов графа), in A. A. Fridman (ed.),
*Issledovaniya po Diskretnoi Optimizatsii* (Studies in Discrete Optimization), Nauka, Moscow, 1976,
pp. 290–306, in Russian. The audit was made against A. V. Karzanov's English translation,
<https://alexander-karzanov.net/ScannedOld/76_cactus_transl.pdf>, whose page numbers it uses. The
translation has no TeX source and no pictures, and it ends after the construction of the structural graph
in Section 5: the proofs that the paper announces as "given later" are not in it. The Russian original was
not consulted.

The paper numbers no result. Every claim has a label of this formalization, such as [`quadrangle`](../../Dinitz1976/Quadrangle.lean#L19), which
stands in the docstring of its Lean statement and names its row in [`paper_routes.tsv`](paper_routes.tsv), the routes of the
paper's proofs. The labels `fn6-necessary` and `fn6-false` name two results of the formalization on footnote 6, which have
no row there.

Status of the formalization:

- Every mathematical claim of the translation is stated and proved, those made in running text and in
  footnotes included. Footnote 6 is false as printed: it is proved in corrected form, and the printed form
  is refuted in Lean (E7).
- The paper cites no other work, and nothing is taken from the literature.
- There is no `sorry` outside the Challenge and no `axiom`. [`scripts/Audit.lean`](../../scripts/Audit.lean) checks that every
  declaration of the library depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).
- Comparator accepts the Solution against the Challenge, with Lean's kernel and with NanoDa.
- The proofs follow the paper's where the translation has one. Where it has none, the proofs are the
  formalization's own (Section 7).

## 1. Summary

| Kind | Findings |
| --- | --- |
| False as printed | the theorem on crossing minimum cuts, by a misprint in its hypothesis (E6); footnote 6 on systems of partitions (E7); the bound on the number of minimum cuts for a graph with one vertex, under the paper's convention on empty sides (E1) |
| Gaps | that the graph `Δ` of p. 3 is a tree, and its least weight (E4); the existence of p-cuts that neighbor a t-cut (E5); the choice of the first two cuts in the proof of the theorem on cycle, and facts that this proof uses without saying so (E8) |
| Imprecise definitions | "maximal" collections of neighboring p-cuts (E2); the two bundles of a graph with a single p-cut (E3) |
| Misprints | E9, among them property (a) of the main result, printed for the vertices of `Γ` instead of those of `G` |
| Missing hypotheses | two vertices or more (E1); the condition on opposite corners in footnote 6 (E7) |
| Redundant hypotheses | positive weights, for the structure of the p-cuts; connectedness, for the structure of the p-cuts, the lemma on a quadrangle and its consequences; finiteness of the vertices, for the lemma on a quadrangle and the theorem on crossing minimum cuts |
| Use of cited results | the paper cites none |

The main result, the theorems on circumference disposition and on the number of minimum cuts, and the
theorem on cycle hold as stated, with the misprint of property (a) corrected (E9), for every graph with two vertices or more.

## 2. Results from prior work and how the paper uses them

The paper has no list of references, and its proofs use no result of another work. There is nothing in
[`Dinitz1976/External/`](../../Dinitz1976/External).

### Standard facts used without citation

| Fact | Where | In the formalization |
| --- | --- | --- |
| a finite graph has a cut of least weight | throughout | [`WeightedGraph.exists_isMinCut`](../../Dinitz1976/Cuts.lean#L145) |
| a graph is connected exactly when an edge leaves each proper nonempty set of vertices | p. 1 | [`SimpleGraph.connected_iff_forall_exists_adj`](../../Dinitz1976/Basic/Combinatorics/SimpleGraph/Cut.lean#L54) |
| a closed walk crosses a cut an even number of times | p. 1, the proper cuts of a plant | [`SimpleGraph.Walk.even_countP_crosses_iff`](../../Dinitz1976/Basic/Combinatorics/SimpleGraph/Cut.lean#L105) |
| each edge of a tree is a bridge | p. 3 | [`not_isCyclicEdge_of_isTree`](../../Dinitz1976/Parallel/Tree.lean#L217) and [`isBridge_of_not_isCyclicEdge`](../../Dinitz1976/Plants.lean#L252), from Mathlib's `SimpleGraph.isAcyclic_iff_forall_isBridge` |

## 3. Errors and gaps in the paper

### E1. Graphs with one or two vertices (pp. 1 and 2)

The paper gives a cut with an empty side the weight `∞` "by definition". When `G` has a single vertex its
only cut is `(V, ∅)`, which then has the least weight and is a minimum cut. So `G` has one minimum cut,
and `n(n − 1)/2 = 0`: the bound on the number of minimum cuts fails. The claim that a minimum cut is always
proper fails too, since the removal of no edge leaves one component, not two.

The formalization asks that both sides of a minimum cut be nonempty. Then a graph with one vertex has no
minimum cut, and the theorems hold for it, the constructions of Sections 2 and 5 included (a system
without cuts has one bundle, the empty one), except those on the value of `ĉ` ([`IsPlant.minWeight_eq`](../../Dinitz1976/Plants.lean#L502),
[`constructedTree_cuts`](../../Dinitz1976/Parallel/Construction.lean#L151)), which assume two vertices or more: the least weight of a cut of a graph with one vertex is
not defined. On two vertices or more the two definitions agree
([`WeightedGraph.isMinCut_iff_extCutWeight`](../../Dinitz1976/Cuts.lean#L172)).

Footnote 3 says that the graphs that attain the bound become cycles when parallel edges are merged. Two
vertices joined by edges attain it, and become a single edge. The formal statement counts this graph, and a single
vertex, as cycles ([`number_eq_iff`](../../Dinitz1976/Number.lean#L402)).

### E2. Maximal collections of neighboring p-cuts (p. 3)

"Therefore, each (maximal) collection of pairwise neighboring p-cuts is constructed canonically and is
determined by a p-cut and one of the two sets `X`, `X̄` forming it. We call such a collection a p-bundle."
The collection `S(X) ∪ {R}` need not be maximal. On the path `a - b - c` with equal weights, the p-cuts are
`({a}, {b, c})` and `({a, b}, {c})`, and they neighbor each other. The bundle determined by the first cut
and the side `{a}` consists of that cut alone, and is contained in the collection of both. The paper needs
this bundle: `a` is attributed to it.

The formalization defines a bundle as the collection determined by a cut and one of its sides. Pairwise
neighboring cuts are always in one bundle ([`IsParallelSystem.exists_bundle_of_pairwise`](../../Dinitz1976/Parallel/System.lean#L374)), and a bundle is
determined by each of its cuts with the side that contains it ([`IsParallelSystem.branches_eq_of_mem`](../../Dinitz1976/Parallel/System.lean#L348)).

### E3. A graph with a single p-cut (p. 3)

A graph with two vertices has one p-cut `R`, and its two bundles are both the collection `{R}`. As
collections of cuts they are equal, while the structural tree needs two vertices. The paper's sentence on
one-cut bundles ("when `S` consists of a single cut `R = (X, X̄)` and is determined by `R` and `X`") shows that
the side is part of the bundle.

In the formalization a bundle is a set of sides: for each of its cuts, the side that points away from the
bundle. This is the cut and the side in one object, and the two bundles of a single cut differ.

### E4. The tree `Δ` of p. 3

"Proposition. (a) The constructed graph `Δ` is a tree in which all edges have the weight `ĉ(Δ) = ĉ = ĉ(G)`." The
proof begins "Each proper cut in the tree consists of a single edge", and gives no reason why `Δ` is a tree, nor why
its edges have the weight `ĉ`. Both hold. An edge of `Δ` joins the two bundles of a p-cut, and is the only edge between
the bundles on the two sides of that cut, so it is on no cycle; and the edges of `G` routed through it are those of
the p-cut, whose weight is `ĉ` ([`constructedTree_isTree`](../../Dinitz1976/Parallel/Construction.lean#L123)). The equality `ĉ(Δ) = ĉ(G)` also needs an edge of `Δ`,
that is, a p-cut, since a tree with one vertex has no cut with nonempty sides. That `G` has one follows from the
theorem on crossing minimum cuts, which comes later (E5; [`constructedTree_cuts`](../../Dinitz1976/Parallel/Construction.lean#L151)).

### E5. The p-cuts that neighbor a t-cut (p. 4)

"Select in it the cuts neighboring to `R` (from both sides). One can check that these p-cuts form a p-bundle
`S`." A bundle has a cut, so this needs a p-cut, and that a graph with a t-cut has one is not said. It
follows from the theorem on crossing minimum cuts, which comes later on the page: two vertices that a
minimum cut separates are separated by a p-cut. The same argument gives neighboring p-cuts on both sides of `R`
([`WeightedGraph.IsTCut.exists_neighbors`](../../Dinitz1976/Internal.lean#L201)). The equality `ĉ(Δ) = ĉ(G)` of p. 3 needs a p-cut too (E4).

### E6. The theorem on crossing minimum cuts (p. 4)

The hypothesis is printed "`X ∩ Y ≠ ∅ ≠ Ȳ ∩ Ȳ`", with the complement of `Y` twice. The second condition
must be `X̄ ∩ Ȳ ≠ ∅`. As printed it says only that `Ȳ` is not empty, and the theorem is false: on the
path `a - b - c` with equal weights, `X = {a, b}` and `Y = {b, c}` are sides of minimum cuts, `X ∩ Y = {b}`
and `Ȳ = {a}` are not empty, and the cut `({b}, {a, c})` has twice the least weight. The
paper derives the theorem from the lemma on a quadrangle and uses it on p. 5 for transversal cuts, so only one
reading can be intended.

The formalization states the theorem with `X̄ ∩ Ȳ ≠ ∅` ([`crossing`](../../Dinitz1976/Quadrangle.lean#L127)).

### E7. Footnote 6 (p. 4)

"Below we prove in essence that if a set `V` and a system of its partitions satisfy the assertion in this
theorem, then the related 'structural graph' for this system is a plant." Read as the existence of a plant and a map
that represent the system as in (a) and (b) of the main result, this is false. Take all the
partitions of a set of four elements into two nonempty sets. The intersection of two of their sides
is again a side when it and the intersection of the complements are not empty, so the assertion holds. But the
seven partitions cannot be the images of the proper cuts of a plant: these are arcs in a cyclic order of the
elements, and there are at most six such partitions of four elements ([`fn6_false`](../../Dinitz1976/Systems.lean#L634)).

The proof of the paper uses more than the theorem on crossing minimum cuts. By the lemma on a quadrangle,
the opposite corners of two transversal minimum cuts are not joined by an edge, so the partition
`((X ∩ Y) ∪ (X̄ ∩ Ȳ), (X ∩ Ȳ) ∪ (X̄ ∩ Y))` has the weight `2ĉ` and is not a minimum cut. With this condition
the footnote is true: a system of partitions of a finite set that satisfies the assertion of the theorem, and in
which this partition is not in the system when `(X, X̄)` and `(Y, Ȳ)` are transversal partitions of the
system, is represented by a plant ([`IsCrossingSystem.exists_plant`](../../Dinitz1976/Systems.lean#L526)). The condition is also necessary
([`Represents.opposite_notMem`](../../Dinitz1976/Systems.lean#L593)). Dinitz and Nutov prove this characterization (Section 10).

### E8. The proof of the theorem on cycle (pp. 5 and 6)

- "We start with taking an arbitrary pair of interior t-cuts in `G_S`. By the lemma on quadrangle, the
  factor-graph induced by the partition (into four sets) ... is a `ĉ`-cycle". Two interior t-cuts may be
  parallel, and then they part the vertices into three sets: on a cycle with five vertices, the cuts of
  `{1, 2}` and `{3, 4}`. The pair must be transversal.
- That there is such a pair is not said. The image in `G_S` of the given internal t-cut is a t-cut of `G_S`, so it is
  transversal to a minimum cut of `G_S`, which is a t-cut of `G_S` too.
- "Since `c(R) = ĉ`, it follows that `R` separates at most two classes in `P`." This also needs that
  the weight between the two parts of each separated class `D` is `ĉ/2`. The lemma on a quadrangle gives it
  for `R` and `R_D`, which are transversal because `R` also separates `A`, a class outside of `D`.
- The new partition is a `ĉ`-cycle only if no edge joins `A₁` and `C`, which is not said. It follows from
  `c(A, C) = ĉ/2 = c(A₂, C)`.
- The proof applies the lemma on a quadrangle in `G_S` with the value `ĉ` of `G`. The two least weights are
  equal because every cut of `G_S` is a cut of `G`, and a cut of the bundle is a minimum cut of both
  ([`shrunkGraph_minWeight`](../../Dinitz1976/Cycle/Shrink.lean#L189)).

- "Since any p-cut in `G_S` separates a single vertex of `G_S`, `R_A` is a t-cut" (p. 5) also needs two vertices outside
  `A`, which holds because the cyclic partition has four classes or more.

The theorem holds, and the formal proof fills these steps along the paper's lines.

### E9. Misprints

| Place | Printed | Read |
| --- | --- | --- |
| p. 1 | "(an edges contained in no cycle)" | an edge |
| p. 2, main result (a) | "for `v₁, v₂ ∈ V(Γ)`, `φ(v₁) = φ(v₂)` holds if and only if" | `v₁, v₂ ∈ V(G)`: `φ` is defined on `V(G)` |
| p. 4 | "minimum-weigh cuts" | minimum-weight |
| p. 4, proof of the lemma on a quadrangle | "`½ Σᵢ R(Aᵢ) = 2ĉ`" | `½ Σᵢ c(R_{Aᵢ}) = 2ĉ` |
| p. 5 | "possible parallel edge" | parallel edges |
| pp. 5 and 6 | "interior t-cut" | internal, the word defined on p. 4 |
| p. 2 | "makes the graph `Γ` as a good model" | makes the graph `Γ` a good model |
| p. 3 | "let `R` separates `X'`"; p. 6, "let for definiteness `R` separates `B`" | separate |
| p. 6, end of the proof of the theorem on cycle | "a partition of `V(G)`" | of `V(G_S)` |
| p. 6, construction of `Γ'` | "the corresponding vertices `x_{S'}` are connected in the cycle `G_S`" | the vertices `x_{R(S,S')}`, which are those of `G_S` |

## 4. Missing hypotheses

| Where | Missing hypothesis | Counterexample without it | In the formalization |
| --- | --- | --- | --- |
| number of minimum cuts, "a minimum cut is always proper" | two vertices or more, when a cut with an empty side has the weight `∞` | a single vertex (E1) | none needed: the sides of a minimum cut are nonempty |
| theorem on crossing minimum cuts | `X̄ ∩ Ȳ ≠ ∅`, misprinted | a path with three vertices (E6) | `h₂` in [`crossing`](../../Dinitz1976/Quadrangle.lean#L127) |
| footnote 6 | the partition into the unions of opposite corners is not in the system | all the partitions of four elements (E7) | `hdiag` in [`IsCrossingSystem.exists_plant`](../../Dinitz1976/Systems.lean#L526) |

## 5. Redundant hypotheses

| Result | Hypothesis that is not needed | Lean |
| --- | --- | --- |
| structure of the system of p-cuts, and the constructed tree (pp. 2 and 3) | the weights are positive | left out in the library ([`pcuts_structure`](../../Dinitz1976/Parallel/Construction.lean#L175), [`constructedTree_isTree`](../../Dinitz1976/Parallel/Construction.lean#L123)), kept in the Challenge |
| structure of the system of p-cuts (p. 2) | the graph is connected | kept: the paper's proof, through the constructed tree, uses it. The statement follows without it from footnote 5 ([`IsParallelSystem.exists_tree`](../../Dinitz1976/Parallel/Tree.lean#L304)) |
| lemma on a quadrangle, crossing minimum cuts, the classes of the p-cuts (p. 4) | the graph is connected | left out in the library and in the Challenge |
| lemma on a quadrangle, crossing minimum cuts (p. 4) | the set of vertices is finite | left out in the library and in the Challenge |
| the p-cuts and the t-cuts of `G_S` (p. 5), "every t-cut is internal for one bundle" (p. 4) | positive weights, connectedness | left out in the library |

## 6. How the formalization reads the paper

- **Graphs.** A graph `G` is a `WeightedGraph V E`: a type `V` of vertices, a type `E` of edges, the pair of
  ends of each edge and its real weight. Parallel edges and loops are allowed; footnote 3 speaks of
  parallel edges. The theorems assume that `V` and `E` are finite, that the graph is connected and that the
  weights are positive.
- **Cuts.** A cut is given by one side `X`, the other being its complement. Where cuts are counted or mapped,
  a cut is the unordered pair of its sides, `s(X, Xᶜ)`, so that `(X, X̄)` and `(X̄, X)` are one cut.
- **Minimum cuts** have nonempty sides (E1). A **proper cut** is one the removal of whose edges leaves exactly two
  connected components.
- **Neighboring cuts** (p. 3): no cut other than `R` and `R'` lies between them. Read with `⊂` as inclusion, the
  definition of a cut between `R` and `R'` would count `R` and `R'` themselves, and no two cuts would neighbor.
- **Plants** are simple graphs, so that a simple cycle has three vertices or more, and connected. The weights
  `ĉ` and `ĉ/2` are put on their edges by [`cPlant`](../../palomar/Dinitz1976/Challenge.lean#L136). The paper's constructions give such graphs: a bundle with an internal
  t-cut has at least four cuts.
- **The map of cuts** `ρ*` is [`pullCut`](../../palomar/Dinitz1976/Challenge.lean#L120). In (b) of the main result, `φ*` maps the set of proper cuts of `Γ`
  onto the set of minimum cuts of `G`: the image is equal to this set.
- **"An almost one-to-one correspondence"** (p. 2) has no precise statement. The formalization proves that the
  plant of Section 5 gives each t-cut once and each p-cut at most three times
  ([`main_result_almost_injective`](../../Dinitz1976/Structural/Main.lean#L251)): from the edge of the p-cut, and from the pairs of cycle edges at its ends.
- **Circumference disposition.** The vertices are distinct points of the circle `AddCircle 1`, and the sides of
  a minimum cut are the sets of vertices on the two open arcs between two points of the circle.
- **The number of minimum cuts.** The cycle with `n` vertices is `weightedCycle n w`. For `n = 2` it has two
  parallel edges and for `n = 1` a loop, and it attains the bound for every `n ≥ 1`. In footnote 3 the
  graphs that attain the bound are described by a numbering of the vertices by `ℤ/n`: the total weight between two vertices is
  the same positive number for consecutive vertices and `0` for the others.
- **Systems of parallel partitions.** Section 2 is proved for a finite system of parallel partitions of a set
  ([`IsParallelSystem`](../../Dinitz1976/Parallel/System.lean#L26)), as footnote 5 says, and applied to the p-cuts. A bundle is a set of sides (E3).
- **The structural graph** `Γ'` of Section 5 has the unlabeled bundles and the vertices `x_{S,S'}` as its vertices
  ([`structuralGraphOf`](../../Dinitz1976/Structural/Graph.lean#L66)). It is defined directly, and [`structuralGraph_from_insertedTree`](../../Dinitz1976/Structural/Inserted.lean#L234) proves that it is the graph that
  the paper obtains from the tree `Δ'` by removing the stars of the labeled vertices.
  "In the same order as the corresponding vertices `x_{S'}` are connected in the cycle `G_S`" is read for the
  vertices `x_{R(S,S')}` of `G_S` (E9), as the relation of being joined by an edge in `G_S`. Section 5 announces a
  graph `Γ = Γ(G)` and ends with `Γ'`, and does not define the map `φ`. The formalization takes `Γ'` for `Γ`, and
  for `φ` the map that sends each vertex to the vertex of `Γ'` of the bundle to which it is attributed.
- **The constructed tree** of p. 3 is built from the graph as the paper does, by routing each edge along
  the bundles between its ends ([`constructedTree`](../../Dinitz1976/Parallel/Construction.lean#L31)), and is equal to the graph whose vertices are the bundles and whose
  edges are the p-cuts ([`constructedTree_edges`](../../Dinitz1976/Parallel/Construction.lean#L137)).

One statement is corrected: footnote 6 (E7). The misprints of the theorem on crossing minimum cuts (E6) and of
property (a) of the main result (E9) are read as the paper intends.

## 7. Departures from the paper's proofs

No proof departs from an argument that the translation gives. The gaps of the proof of the theorem on cycle are
filled along its lines (E5, E8).

The translation has no proof of the following claims, and the arguments are the formalization's.

| Claim | What the paper says | The formalization's argument |
| --- | --- | --- |
| the last step of the main result (p. 6) | `Γ'` "is, obviously, a `ĉ`-plant"; the text ends there | the proper cuts of `Γ'` are found from its edges: one edge of a p-cut, or two edges of one inserted cycle. The cuts of the second kind are given by the arcs of the cycle. By the theorem on cycle and the claims of p. 5 on the cuts of `G_S`, an arc with one vertex, or with all but one, gives a p-cut of the bundle, and the other arcs give its internal t-cuts |
| theorem on circumference disposition (p. 2) | "the main result implies" it | a plant has a closed walk through all its vertices that passes each edge on no cycle at most twice and each cycle at most once. The walk crosses a proper cut at most twice, so that the order of the first visits to the vertices makes one side of the cut an interval |
| theorem on the number of minimum cuts (p. 2) | "the main result implies" it | by the theorem on circumference disposition, a minimum cut is given by two of the `n` gaps between consecutive points |
| footnote 3 | "Using the proof of this theorem given later, one can show" | at equality, every two gaps give a minimum cut. For four vertices or more, the lemma on a quadrangle, applied to the cuts of `{i, i + 1}` and `{i − 1, i}`, gives the weights between the vertices; for three, the cuts of the single vertices give them |
| footnote 6, corrected (p. 4) | "Below we prove in essence" | the proof of the theorem on cycle without weights: the four corners of two transversal partitions are refined to a cyclic partition of the set whose classes no partition of the system crosses. Then Section 5 applies |
| that `Δ` is a tree whose edges have the weight `ĉ` (p. 3) | the proof speaks of the cuts of "the tree", and does not show that `Δ` is one (E4) | each edge of `Δ` is the only edge between the bundles on the two sides of its p-cut, so it is on no cycle; the edges of `G` routed through it are those of the p-cut |
| the claims stated without an argument, or with "it is easy to see", "one can check", "obviously" | no argument | direct proofs, by the definitions |

## 8. What each result depends on

No result depends on prior work, and each depends only on the standard axioms. The table gives the claims of the
paper that each formal proof uses, by their labels.

| Result | Label | Lean | Results of the paper used |
| --- | --- | --- | --- |
| A minimum cut is proper (p. 1) | `min-proper` | [`WeightedGraph.IsMinCut.isProperCut`](../../Dinitz1976/Cuts.lean#L300) | none |
| Convention on empty sides (p. 1) | `min-convention` | [`WeightedGraph.isMinCut_iff_extCutWeight`](../../Dinitz1976/Cuts.lean#L172) | none |
| Plants, I and II (p. 1) | `plant-equiv` | [`isPlant_iff_edgeInOneCycle`](../../Dinitz1976/Plants.lean#L56) | none |
| Trees and cactuses are plants (p. 1) | `plant-generalizes` | [`isPlant_of_isTree_or_cactus`](../../Dinitz1976/Plants.lean#L160) | `plant-equiv` |
| Proper cuts of a plant (p. 1) | `plant-cuts` | [`IsPlant.isProperCut_iff`](../../Dinitz1976/Plants.lean#L374) | `plant-equiv` |
| Proper cuts of a plant, one edge (p. 1) | `plant-cuts-one` | [`IsPlant.existsUnique_cut_one`](../../Dinitz1976/Plants.lean#L416) | none |
| Proper cuts of a plant, two edges (p. 1) | `plant-cuts-two` | [`IsPlant.existsUnique_cut_two`](../../Dinitz1976/Plants.lean#L426) | `plant-equiv` |
| Least weight in a plant (p. 1) | `plant-min-weight` | [`IsPlant.minWeight_eq`](../../Dinitz1976/Plants.lean#L502) | `min-proper`, `plant-cuts` |
| Minimum cuts of a plant (p. 1) | `plant-min` | [`IsPlant.minCuts_eq`](../../Dinitz1976/Plants.lean#L520) | `plant-min-weight`, `plant-cuts`, `min-proper` |
| Main result (p. 2) | `main` | [`main_result`](../../Dinitz1976/Structural/Main.lean#L241) | `structural-main`, `gamma` |
| Almost one-to-one (p. 2) | `almost` | [`main_result_almost_injective`](../../Dinitz1976/Structural/Main.lean#L251) | `structural-main`, `gamma` |
| Circumference disposition (p. 2) | [`circumference`](../../Dinitz1976/Circumference.lean#L78) | [`circumference`](../../Dinitz1976/Circumference.lean#L78) | `plant-cuts`, `plant-equiv`, `main` |
| Number of minimum cuts, bound (p. 2) | `number` | [`number_le`](../../Dinitz1976/Number.lean#L81) | `plant-cuts`, `plant-equiv`, `main` |
| Number of minimum cuts, cycle (p. 2) | `number-attained` | [`number_weightedCycle`](../../Dinitz1976/Number.lean#L134) | `number` |
| Footnote 3 (p. 2) | `fn3` | [`number_eq_iff`](../../Dinitz1976/Number.lean#L402) | `plant-cuts`, `plant-equiv`, `main`, [`quadrangle`](../../Dinitz1976/Quadrangle.lean#L19), `number-attained` |
| System of p-cuts (p. 2) | `pcuts` | [`pcuts_structure`](../../Dinitz1976/Parallel/Construction.lean#L175) | `pcuts-construction-a`, `attributed`, `psi-star`, `two-bundles`, `shared-cut` |
| Footnote 5 (p. 2) | `fn5` | [`IsParallelSystem.exists_tree`](../../Dinitz1976/Parallel/Tree.lean#L304) | `attributed`, `tree`, `psi-star` |
| A cut separates one side only (p. 3) | `not-both` | [`IsParallelSystem.not_separate_both`](../../Dinitz1976/Parallel/System.lean#L320) | none |
| Cuts of a bundle (p. 3) | `neighboring` | [`IsParallelSystem.neighboring_of_mem_branches`](../../Dinitz1976/Parallel/System.lean#L326) | none |
| Bundles are canonical (p. 3) | `canonical` | [`IsParallelSystem.branches_eq_of_mem`](../../Dinitz1976/Parallel/System.lean#L348) | `neighboring` |
| Neighboring cuts are in one bundle (p. 3) | `maximal-in-bundle` | [`IsParallelSystem.exists_bundle_of_pairwise`](../../Dinitz1976/Parallel/System.lean#L374) | none |
| Attributed vertices, between any two cuts (p. 3) | `attributed-between` | [`attributed_iff_between`](../../Dinitz1976/Parallel/System.lean#L478) | none |
| Attributed vertices (p. 3) | `attributed` | [`IsParallelSystem.existsUnique_attributed`](../../Dinitz1976/Parallel/System.lean#L455) | none |
| A bundle without vertices (p. 3) | `empty-bundle` | [`exists_isBundle_forall_not_attributed`](../../Dinitz1976/EmptyBundle.lean#L40) | none |
| Shared cut of two bundles (p. 3) | `shared-cut` | [`IsParallelSystem.shared_cut_unique`](../../Dinitz1976/Parallel/System.lean#L488) | none |
| Two bundles of a cut (p. 3) | `two-bundles` | [`IsParallelSystem.bundles_of_cut`](../../Dinitz1976/Parallel/System.lean#L516) | none |
| Chain of p-cuts (p. 3) | [`chain`](../../Dinitz1976/Parallel/System.lean#L538) | [`IsParallelSystem.chain_total`](../../Dinitz1976/Parallel/System.lean#L541) | none |
| Chain, consecutive cuts (p. 3) | `chain-consecutive` | [`IsParallelSystem.chain_consecutive`](../../Dinitz1976/Parallel/System.lean#L551) | `canonical` |
| Chain, ends (p. 3) | `chain-ends` | [`IsParallelSystem.chain_ends`](../../Dinitz1976/Parallel/System.lean#L561) | none |
| The structural graph of parallel cuts is a tree (p. 3) | `tree` | [`IsParallelSystem.structuralTree_isTree`](../../Dinitz1976/Parallel/Tree.lean#L164) | `two-bundles` |
| Constructed tree, (a) (p. 3) | `pcuts-construction-a` | [`constructedTree_isTree`](../../Dinitz1976/Parallel/Construction.lean#L123) | `two-bundles`, `shared-cut`, `tree` |
| Constructed tree, (b) (p. 3) | `pcuts-construction-b` | [`constructedTree_edges`](../../Dinitz1976/Parallel/Construction.lean#L137) | `two-bundles`, `shared-cut` |
| Proper cuts of a tree (p. 3) | `tree-one-edge` | [`isProperCut_iff_of_isTree`](../../Dinitz1976/Parallel/Tree.lean#L221) | `plant-cuts` |
| Cuts of a tree (p. 3) | `pcuts-tree-cuts` | [`tree_cuts`](../../Dinitz1976/Parallel/Tree.lean#L337) | `tree-one-edge`, `plant-min`, `plant-min-weight`, `plant-cuts`, `min-proper` |
| Cuts of the constructed tree (p. 3) | `pcuts-constructed-cuts` | [`constructedTree_cuts`](../../Dinitz1976/Parallel/Construction.lean#L151) | `pcuts-construction-a`, [`crossing`](../../Dinitz1976/Quadrangle.lean#L127), `two-bundles`, `pcuts-tree-cuts`, `plant-min-weight` |
| The map of cuts to the tree (p. 4) | `psi-star` | [`IsParallelSystem.psi_star`](../../Dinitz1976/Parallel/Tree.lean#L286) | `attributed`, `two-bundles`, `tree-one-edge`, `tree` |
| Cuts that neighbor a parallel cut (p. 4) | `internal` | [`IsParallelSystem.internal`](../../Dinitz1976/Internal.lean#L135) | none |
| Internal t-cuts (p. 4) | `internal-tcut` | [`existsUnique_isInternal`](../../Dinitz1976/Internal.lean#L191) | `internal` |
| Neighbors of a t-cut on both sides (p. 4) | `internal-both` | [`WeightedGraph.IsTCut.exists_neighbors`](../../Dinitz1976/Internal.lean#L201) | [`crossing`](../../Dinitz1976/Quadrangle.lean#L127) |
| Lemma on a quadrangle (p. 4) | [`quadrangle`](../../Dinitz1976/Quadrangle.lean#L19) | [`quadrangle`](../../Dinitz1976/Quadrangle.lean#L19) | none |
| Crossing minimum cuts (p. 4) | [`crossing`](../../Dinitz1976/Quadrangle.lean#L127) | [`crossing`](../../Dinitz1976/Quadrangle.lean#L127) | [`quadrangle`](../../Dinitz1976/Quadrangle.lean#L19) |
| Footnote 6, corrected (p. 4) | `fn6` | [`IsCrossingSystem.exists_plant`](../../Dinitz1976/Systems.lean#L526) | `internal`, `attributed`, `two-bundles`, `shared-cut`, `tree`, `plant-equiv`, `plant-cuts` |
| Footnote 6, the condition is necessary (p. 4) | `fn6-necessary` | [`Represents.opposite_notMem`](../../Dinitz1976/Systems.lean#L593) | `plant-cuts`, `plant-equiv` |
| Footnote 6 is false as printed (p. 4) | `fn6-false` | [`fn6_false`](../../Dinitz1976/Systems.lean#L634) | `fn6-necessary` |
| Main result by footnote 6, another argument | none | [`main_result_of_exists_plant`](../../Dinitz1976/Systems.lean#L688) | [`crossing`](../../Dinitz1976/Quadrangle.lean#L127), `fn6`, [`quadrangle`](../../Dinitz1976/Quadrangle.lean#L19) |
| Classes partition the vertices (p. 4) | `classes-partition` | [`isPartition_cutClass`](../../Dinitz1976/Quadrangle.lean#L171) | none |
| Classes of the p-cuts (p. 4) | [`classes`](../../palomar/Dinitz1976/Challenge.lean#L242) | [`isCutClass_pCut_iff`](../../Dinitz1976/Quadrangle.lean#L225) | [`crossing`](../../Dinitz1976/Quadrangle.lean#L127) |
| Least weight in G_S (p. 5) | `gs-weight` | [`shrunkGraph_minWeight`](../../Dinitz1976/Cycle/Shrink.lean#L189) | none |
| p-cuts of G_S (p. 5) | `gs-pcuts` | [`shrunkGraph_isPCut_iff`](../../Dinitz1976/Cycle/Shrink.lean#L245) | `gs-transversal` |
| Transversality in G_S (p. 5) | `gs-transversal` | [`transversal_unshrink`](../../Dinitz1976/Cycle/Shrink.lean#L199) | none |
| t-cuts of G_S (p. 5) | `gs-tcuts` | [`shrunkGraph_isTCut_iff`](../../Dinitz1976/Cycle/Shrink.lean#L296) | `gs-transversal` |
| Theorem on cycle (p. 5) | `cycle` | [`cycle_theorem`](../../Dinitz1976/Cycle/Theorem.lean#L92) | `internal-both`, `gs-pcuts`, `gs-weight`, `gs-tcuts`, [`quadrangle`](../../Dinitz1976/Quadrangle.lean#L19) |
| Remark on the t-cuts of G_S (p. 6) | `cycle-remark` | [`cycle_remark`](../../Dinitz1976/Cycle/Theorem.lean#L157) | `internal-both`, `min-proper`, `gs-weight`, `plant-equiv`, `plant-cuts`, `cycle`, `gs-pcuts` |
| The tree with inserted vertices (p. 6) | `inserted-tree` | [`IsParallelSystem.insertedTree_isTree`](../../Dinitz1976/Structural/Inserted.lean#L138) | `tree`, `two-bundles` |
| The structural graph from this tree (p. 6) | `gamma-construction` | [`structuralGraph_from_insertedTree`](../../Dinitz1976/Structural/Inserted.lean#L234) | none |
| The structural graph is a plant (p. 6) | `gamma` | [`structuralGraphOf_isPlant`](../../Dinitz1976/Structural/Main.lean#L105) | `gs-tcuts`, `plant-cuts`, `plant-min-weight`, `min-proper`, `plant-equiv`, `cycle`, `internal-both`, `two-bundles`, `shared-cut`, `tree` |
| The structural graph represents the minimum cuts (pp. 2, 6) | `structural-main` | [`structuralGraphOf_represents`](../../Dinitz1976/Structural/Main.lean#L127) | `gs-tcuts`, `plant-cuts`, `plant-min-weight`, `min-proper`, `plant-equiv`, `cycle`, `internal-both`, `attributed`, `two-bundles`, `shared-cut`, `tree`, [`crossing`](../../Dinitz1976/Quadrangle.lean#L127), `internal-tcut` |

The route check ([`scripts/route_check.py`](../../scripts/route_check.py)) compares the formal proofs with
[`paper_routes.tsv`](paper_routes.tsv), the results that each of the paper's proofs uses. The differences are in
[`route_differences.tsv`](route_differences.tsv), each with its reason: most are uses that the paper leaves
implicit, or belong to proofs that the translation lacks.

## 9. Not formalized

- The algorithm for the structural graph, with a complexity "of order close to `np`" (p. 2): an announcement
  without a precise statement, "beyond this paper". Karzanov and Timofeev published an algorithm in 1986
  (Section 10).
- The remarks that the structural graph is "a good model" and that its formation is "rather simple" (p. 2), and
  that `G_S` "is viewed, to some extent, as the star" of `x_S` in the tree `Δ` (p. 5).

## 10. The paper in the literature

The search was made on 23 December 2026: web searches, Crossref, arXiv, and the reference lists of the papers on
minimum cuts below. The works kept are those that prove the paper's results again, extend them, or build
the structural graph, which is known today as the cactus representation of the minimum cuts.

### Before the paper

- R. E. Bixby, "The minimum number of edges and vertices in a graph with edge connectivity n and m n-bonds",
  Networks 5 (1975), 253–298, <https://doi.org/10.1002/net.1975.5.3.253>, announced in 1974
  (<https://doi.org/10.1090/S0002-9904-1974-13557-3>), studies the graphs with a given number of minimum
  cuts. According to Naor and Vazirani (1991, below), its Lemmas 1 and 2 are the lemma on a quadrangle and the
  partition of the vertices into a cycle of classes by crossing minimum cuts, and the quadratic bound on the
  number of minimum cuts can be derived from the second. The article itself was not read.
- M. V. Lomonosov and V. P. Polesskii, "Lower bound of network reliability", Problemy Peredachi Informatsii 8:2
  (1972), 47–53, in English Problems of Information Transmission 8 (1972), 118–123, <https://www.mathnet.ru/eng/ppi824>,
  prove, in Remark 2 (formula (13), pp. 50–51), that a graph with `n` vertices has at most `n(n − 1)/2` minimum cuts, as
  a corollary of a lower bound on the probability that a network stays connected, and state without proof that only
  the cycles with equal bundles of parallel edges attain it. Their graphs have no weights. Cong and Xu (2026, below)
  cite the bound to an earlier article of the same authors, Problemy Peredachi Informatsii 7:4 (1971), 78–81,
  <https://www.mathnet.ru/eng/ppi1665>, in which it was not found.

The paper adds the structural graph, which represents all the minimum cuts at once, and arbitrary positive weights;
it proves the bound on the number of minimum cuts from the disposition on a circumference. It cites neither work.

### Concurrent work

None was found.

### Since the paper

New proofs and generalizations:

- Ye. Dinitz and Z. Nutov, "Cactus tree type models for families of bisections of a set", undated manuscript,
  <https://www.openu.ac.il/home/nutov/newmod.pdf>. Their Theorem 3.1 says that a family of partitions of a set
  into two parts is represented by a cactus tree if and only if, for two crossing partitions, the four corners
  give partitions of the family and the partition into the two unions of opposite corners is not in it. This is
  the corrected footnote 6 with its converse (E7). They also describe the families that satisfy the first
  condition alone, with complete graphs in place of some cycles, and characterize the families that have a
  disposition on a circumference. The manuscript says that Theorem 3.1 was published as Theorem 4.2 of their paper "A 2-level
  cactus model for the system of minimum and minimum+1 edge-cuts in a graph and its incremental maintenance",
  STOC 1995, 509–518, <https://doi.org/10.1145/225058.225268>, that Fleiner and Jordán announced a similar
  characterization half a year later, and that it can also be deduced from W. H. Cunningham and J. Edmonds, "A
  combinatorial decomposition theory", Canadian Journal of Mathematics 32 (1980), 734–765,
  <https://doi.org/10.4153/CJM-1980-057-7>, and W. H. Cunningham, "Decomposition of submodular functions",
  Combinatorica 3 (1983), 53–68, <https://doi.org/10.1007/BF02579341>.
- T. Fleiner and T. Jordán, "Coverings and structure of crossing families", Mathematical Programming 84 (1999),
  505–518, <https://doi.org/10.1007/s101070050035>, represent the minimizers of a symmetric submodular function on a
  crossing family by a hypercactus, a tree-like arrangement of cycles and hyperedges; for the minimum cuts of a graph it
  is a cactus. S. Fujishige, "Canonical decompositions of symmetric submodular systems", Discrete Applied Mathematics 5
  (1983), 175–190, <https://doi.org/10.1016/0166-218X(83)90040-9>, is another source of this decomposition.
- E. Cheng, "Edge-augmentation of hypergraphs", Mathematical Programming 84 (1999), 443–465,
  <https://doi.org/10.1007/s101070050032>, and C. Chekuri and C. Xu, "Minimum cuts and sparsification in
  hypergraphs", SIAM Journal on Computing 47 (2018), 2118–2156, <https://doi.org/10.1137/18M1163865>, represent the
  minimum cuts of a hypergraph by a hypercactus; Chekuri and Xu compute it in the time of one minimum cut.
- A. Evangelidou and P. Papasoglu, "A cactus theorem for end cuts", International Journal of Algebra and
  Computation 24 (2014), 95–112, <https://doi.org/10.1142/S0218196714500076>, encode by a cactus the minimal edge cuts
  that separate the ends of an infinite graph; for finite graphs this is the main result.
- T. Fleiner and A. Frank, "A quick proof for the cactus representation of mincuts", EGRES Quick-Proof
  2009-03, <https://egres.elte.hu/www/qp-09-03.html>, give a short proof of the main result: a graph that has a minimum
  cut with two or more vertices on each side, and in which another such cut crosses each of these, is a cycle with equal weights, and the
  general case follows by induction. They note that the proof extends word by word to weights.
- H. N. Gabow, "The minset-poset approach to representations of graph connectivity", ACM Transactions on
  Algorithms 12 (2016), no. 2, Article 24, 1–73, <https://doi.org/10.1145/2764909> (a preliminary version in FOCS 1991,
  812–821, <https://doi.org/10.1109/SFCS.1991.185453>), derives the representation from a poset that represents
  the minimum cuts of a directed graph.
- Ye. Dinitz and A. Vainshtein, "The connectivity carcass of a vertex subset in a graph and its incremental
  maintenance", STOC 1994, 716–725, <https://doi.org/10.1145/195058.195442>, and "The general structure of
  edge-connectivity of a vertex subset in a graph and its incremental maintenance. Odd case", SIAM Journal on
  Computing 30 (2000), 753–808, <https://doi.org/10.1137/S0097539797330045>, represent the minimum cuts that separate a
  given set of vertices. The second article proves the case where the least number of edges of such a cut is odd.
  S. Baswana and A. Pandey, "The connectivity carcass of a vertex subset in a graph: both odd and even case", SOSA
  2025, 385–422, <https://doi.org/10.1137/1.9781611978315.30> (a longer version: <https://arxiv.org/abs/2503.06266>),
  prove both cases.
- O.-H. S. Lo, J. M. Schmidt and M. Thorup, "Compact cactus representations of all non-trivial min-cuts", Discrete
  Applied Mathematics 303 (2021), 296–304, <https://doi.org/10.1016/j.dam.2020.03.046>: for a simple graph of minimum
  degree `δ`, a cactus with `O(n/δ)` vertices represents the minimum cuts with two or more vertices on each side.
- R. Bourneuf, J. Carmesin, J. Kurkofka and T. Planken, "An approximate cactus-decomposition for vertex-connectivity",
  preprint, 2026, <https://arxiv.org/abs/2611.01772>, claim that every `k`-connected graph has a cactus-like
  decomposition that displays each `k`-separation up to a bounded change, and that exact ones fail for `k > 2`.

The number of minimum cuts:

- J. Lehel, F. Maffray and M. Preissmann, "Graphs with largest number of minimum cuts", Discrete Applied
  Mathematics 65 (1996), 387–407, <https://doi.org/10.1016/0166-218X(95)00043-Q>, find, by its published summary, the
  largest number of minimum cuts of a `k`-edge-connected multigraph with `n` vertices and the multigraphs that attain
  it. The article itself was not read.
- D. R. Karger, "Global min-cuts in RNC, and other ramifications of a simple min-cut algorithm", SODA 1993, 21–30
  (Theorem 6.1), and D. R. Karger and C. Stein, "A new approach to the minimum cut problem", Journal of the ACM 43
  (1996), 601–640, <https://doi.org/10.1145/234533.234534>, prove the bound `n(n − 1)/2` again: the contraction
  algorithm finds each minimum cut with probability at least `2/(n(n − 1))`.
- A. A. Benczúr, "A representation of cuts within 6/5 times the edge connectivity with applications", FOCS 1995,
  92–102, <https://doi.org/10.1109/SFCS.1995.492466>, represents all the cuts below `6/5` of the least weight in the plane;
  A. A. Benczúr and M. X. Goemans, "Deformable polygon representation and near-mincuts", in *Building Bridges*,
  Springer 2008, 103–135, <https://doi.org/10.1007/978-3-540-85221-6_3>, give the polygon representation of these cuts.
- Y. Cong and C. Xu, "Sharp bounds on the number of small cuts", preprint, 2026, <https://arxiv.org/abs/2609.10255>,
  claim sharp exponents for the number of cuts below a multiple of the least weight, settling a conjecture of Henzinger
  and Williamson.
- L. S. Chandran and L. S. Ram, "On the number of minimum cuts in a graph", SIAM Journal on Discrete
  Mathematics 18 (2004), 177–194, <https://doi.org/10.1137/S0895480103427138>, bound the number by the radius, the
  diameter, the degrees and other parameters of a weighted graph.

Algorithms that construct the structural graph:

- A. V. Karzanov and E. A. Timofeev, "Efficient algorithm for finding all minimal edge cuts of a nonoriented
  graph", Cybernetics 22 (1986), 156–162, <https://doi.org/10.1007/BF01074775>.
- D. Naor and V. V. Vazirani, "Representing and enumerating edge connectivity cuts in RNC", WADS 1991, 273–285,
  <https://doi.org/10.1007/BFb0028269>.
- H. Nagamochi and T. Kameda, "Canonical cactus representation for minimum cuts", Japan Journal of Industrial and Applied
  Mathematics 11 (1994), 343–361, <https://doi.org/10.1007/BF03167227>, and "Constructing cactus representation for
  all minimum cuts in an undirected network", Journal of the Operations Research Society of Japan 39 (1996), 135–158,
  <https://doi.org/10.15807/jorsj.39.135>.
- H. Nagamochi, Y. Nakao and T. Ibaraki, "A fast algorithm for cactus representations of minimum cuts", Japan Journal of
  Industrial and Applied Mathematics 17 (2000), 245–264, <https://doi.org/10.1007/BF03167346>.
- L. Fleischer, "Building chain and cactus representations of all minimum cuts from Hao–Orlin in the same asymptotic
  run time", Journal of Algorithms 33 (1999), 51–72, <https://doi.org/10.1006/jagm.1999.1039>.
- D. R. Karger and D. Panigrahi, "A near-linear time algorithm for constructing a cactus representation of minimum
  cuts", SODA 2009, 246–255, <https://doi.org/10.1137/1.9781611973068.28>, a Monte Carlo algorithm.
- K. Kawarabayashi and M. Thorup, "Deterministic edge connectivity in near-linear time", Journal of the ACM 66
  (2019), no. 1, 1–50, <https://doi.org/10.1145/3274663>, for simple graphs.
- Z. He, S.-E. Huang and T. Saranurak, "Cactus representations in polylogarithmic max-flow via maximal isolating
  mincuts", SODA 2024, <https://doi.org/10.1137/1.9781611977912.60>, for hypergraphs and for the cuts that separate given
  vertices, and "Cactus representation of minimum cuts: derandomize and speed up", SODA 2024, 1503–1541,
  <https://doi.org/10.1137/1.9781611977912.61>, a deterministic almost-linear algorithm for weighted graphs.

The Russian original is available as a scan, <https://alexander-karzanov.net/ScannedOld/76_syst-min-cuts_001.pdf>, linked
from A. V. Karzanov's page <https://alexander-karzanov.net/miscellaneous.html>. It has the figures and two sections that
the translation omits: Section 6 ends the proof of the main result, and Section 7 proves the theorem on circumference
disposition from the planarity of a plant. No erratum was found.

### Formalizations

No formalization of the main result, of the theorem on circumference disposition or of the theorem on cycle was found.
Parts of the paper are formalized in Lean elsewhere: in atlas-lean, the lemma on a quadrangle
(<https://github.com/facebookresearch/atlas-lean/pull/31297>), the tree of a system of parallel partitions
(<https://github.com/facebookresearch/atlas-lean/pull/34073>) and the minimum cuts of a weighted cactus
(<https://github.com/facebookresearch/atlas-lean/pull/32680>); in cslib-frontier, the bound `n(n − 1)/2` for connected
multigraphs with weights in the natural numbers, by the contraction argument of Karger and Stein
(<https://github.com/cslib-community/cslib-frontier/pull/3513>). T. Lee's library on cut queries
(<https://github.com/troyjlee/cut-query-complexity>, with the preprint <https://arxiv.org/abs/2611.03107>) reports all the
minimum cuts and bounds their number by a larger quadratic function. These were judged by their public descriptions on
23 December 2026; their code was not consulted. Nothing was found in Isabelle, Rocq, Mizar or HOL.

## 11. What's next

### Open directions

- **Few queries for symmetric submodular functions.** The minimizers of a symmetric submodular function satisfy the
  first condition of the corrected footnote 6, by submodularity and posimodularity, but not always the second: the
  function that is `1` on the nonempty proper subsets of a set of four elements and `0` on the others is symmetric
  and submodular, and its minimizers give all seven partitions, which no plant represents (E7). Their
  representation needs complete graphs in place of some cycles (the semicrossing families of Dinitz and Nutov), or
  hyperedges (Fleiner and Jordán). He, Huang and Saranurak ask whether it can be constructed with few values of the
  function. C. Xu, "All minimum cuts of symmetric submodular functions", preprint, 2026,
  <https://arxiv.org/abs/2611.08253>, computes the canonical decomposition of Cunningham, which represents all the
  minimizers, with `O(n³)` values, as many as Queyranne's algorithm uses for one minimizer. For one minimizer a
  randomized algorithm uses about `n²` values (S. Mukhopadhyay and D. Nanongkai, <https://arxiv.org/abs/2103.15724>);
  whether as few suffice for all of them was not found answered. A formal statement would need a model of computation
  by queries.

### Simpler proofs

- **The main result from footnote 6.** By the lemma on a quadrangle, the minimum cuts satisfy the assertion of the
  theorem on crossing minimum cuts, and the partition into the unions of opposite corners has the weight `2ĉ`, so it is
  not a minimum cut. The corrected footnote then gives the main result at once. The weights are used in the
  lemma alone, and the graph `G_S`, its least weight and the weights in the factor-graphs are not needed. Dinitz and Nutov
  derive the main result in this way. It is proved in Lean as a theorem of its own, [`main_result_of_exists_plant`](../../Dinitz1976/Systems.lean#L688), on which
  the proof of [`main_result`](../../Dinitz1976/Structural/Main.lean#L241) does not rely.
- **Simpler proofs in the literature**: that of Fleiner and Frank for the main result, and that of Karger and Stein for the bound on the
  number of minimum cuts (from Karger 1993), which does not use the structural graph (Section 10).

### The formalization

- The corrected footnote 6 covers the families of Dinitz and Nutov's Theorem 3.1 (i). Their part (ii), the
  families that satisfy only the first condition, represented with complete graphs in place of some cycles, would
  cover the minimizers of every symmetric submodular function. The library has the parts on parallel partitions
  and on cyclic partitions that its proof needs; what is missing is the alternative at a bundle: the partitions
  internal for it are the arcs of a cyclic order, or all the partitions of its classes.
- [`Dinitz1976/Basic/Combinatorics/SimpleGraph/Cut.lean`](../../Dinitz1976/Basic/Combinatorics/SimpleGraph/Cut.lean) holds facts on the edges that leave a set of vertices of a simple
  graph: connectedness by cuts, the graphs with two components, the parity of the crossings of a walk. They import only
  Mathlib and belong in its `Combinatorics/SimpleGraph`.
- [`IsParallelSystem`](../../Dinitz1976/Parallel/System.lean#L26) and the tree of its bundles do not depend on graphs or weights. They represent any finite
  cross-free family of partitions of a set, and could be offered to Mathlib as such; the statement on the cuts of
  the tree is in terms of the weighted graphs of this library, and would be restated by the edges of the tree.
- The theorems on minimum cuts could serve formalizations of the algorithms of Section 10, which assume that the
  structural graph exists.
