# Audit of the paper and the formalization

Paper: E. A. Dinitz, A. V. Karzanov and M. V. Lomonosov, *On the structure of the system of minimum edge
cuts of a graph* (О структуре системы минимальных реберных разрезов графа), in A. A. Fridman (ed.),
*Issledovaniya po Diskretnoi Optimizatsii* (Studies in Discrete Optimization), Nauka, Moscow, 1976,
pp. 290–306, in Russian. The audit was made against the original, a scan,
<https://alexander-karzanov.net/ScannedOld/76_syst-min-cuts_001.pdf>, whose page numbers it uses, and its
footnote numbers. A. V. Karzanov's English translation,
<https://alexander-karzanov.net/ScannedOld/76_cactus_transl.pdf>, ends after the construction of the graph `Γ'` in
Section 5, without the figures; Section 3, "The translation", lists its differences from the original. The least weight
of a cut is `c`, as in the original (the translation writes `ĉ`).

The paper numbers no result. Every claim has a label of this formalization, such as [`quadrangle`](../../Dinitz1976/Quadrangle.lean#L19), which stands in the
docstring of its Lean statement and names its row in [`paper_routes.tsv`](paper_routes.tsv), the routes of the paper's
proofs.

Status of the formalization:

- Every mathematical claim of the original is stated and proved, those made in running text and in footnotes included,
  by the original's argument where it gives one, the plane topology of Section 7 included. The uniqueness of the bundle
  of a vertex (E2) and the theorem on crossing minimum cuts (E5) are false as printed, and the printed forms are refuted
  in Lean. The footnote on systems of partitions (E6) assumes that theorem for the system, and is refuted in Lean with
  the theorem in its corrected form. All three are proved in their closest correct form.
- The one result of another work that the proofs use, the Pontryagin–Kuratowski theorem, is proved in the case the paper
  uses, for plants (Section 2). The plane topology is in the package
  [PlaneGraphs](https://github.com/vltanh/lean4-plane-graphs), on the Jordan curve theorem and the theorem on theta curves of
  [ContinuumTheory](https://github.com/vltanh/lean4-continuum-theory).
- There is no `sorry` outside the Challenge and no `axiom`. [`scripts/Audit.lean`](../../scripts/Audit.lean) checks that every declaration of the
  library, of PlaneGraphs and of ContinuumTheory depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).
- Comparator accepts the Solution against the Challenge, with Lean's kernel and with NanoDa.
- The proofs follow the original's, except at the steps listed with their reasons in Section 7.

## 1. Summary

| Kind | Findings |
| --- | --- |
| False as printed | the theorem on crossing minimum cuts, which lacks a hypothesis and has `X ∪ Y` for `X ∩ Y` (E5); the uniqueness of the bundle of a vertex, the rule for a bundle with one cut being empty (E2); the bound on the number of minimum cuts for a graph with one vertex, under the paper's convention on empty sides (E1) |
| False with the corrected theorem on crossing minimum cuts | the footnote on systems of partitions, which assumes this theorem for the system (E6) |
| Gaps | that the graph `Δ` is a tree, and its least weight (E3); the existence of p-cuts that neighbor a t-cut (E4); the existence of a transversal pair and facts that the proof of the theorem on cycle uses without saying so (E7); the contraction of `Γ'` and the preservation of transversality by `φ*` (E8); the proof of the theorem on circumference disposition: the move of the components out of a cycle, the boundary of the thickened drawing, the two parts of a cut (E9) |
| Misprints | E10 |
| Missing hypotheses | two vertices or more (E1); `X̄ ∩ Ȳ ≠ ∅` in the theorem on crossing minimum cuts (E5); the condition on opposite corners in the footnote on systems of partitions (E6) |
| Redundant hypotheses | positive weights and connectedness, for the structure of the p-cuts; connectedness and finiteness, for the lemma on a quadrangle and its consequences |
| Use of cited results | the Pontryagin–Kuratowski theorem (p. 304), applied correctly |

The main result, the theorems on circumference disposition and on the number of minimum cuts, and the
theorem on cycle hold as stated for every graph with two vertices or more.

The translation adds and changes some text, and has misprints of its own: Section 3, "The translation".

## 2. Results from prior work and how the paper uses them

The paper has no list of references. Its proofs use one named result of another work, in the proof of the
theorem on circumference disposition, and some plane topology without citation.

### Proved in `External/`

| Result | Where the paper uses it | Source | Theorem in `External/` | Argument |
| --- | --- | --- | --- | --- |
| the Pontryagin–Kuratowski theorem: a graph with no part homeomorphic to `K₅` or `K₃,₃` is planar | p. 304, for a plant | K. Kuratowski, "Sur le problème des courbes gauches en topologie", Fundamenta Mathematicae 15 (1930), 271–283; L. S. Pontryagin, unpublished | `External.Kuratowski1930` | the case the paper uses, for plants, by the direct construction that the paper's footnote 4 mentions: a drawing of a cactus inside a wedge, in the package PlaneGraphs |

### Standard facts used without citation

| Fact | Where | In the formalization |
| --- | --- | --- |
| a finite graph has a cut of least weight | throughout | [`WeightedGraph.exists_isMinCut`](../../Dinitz1976/Cuts.lean#L145) |
| a graph is connected exactly when an edge leaves each proper nonempty set of vertices | p. 291 | [`SimpleGraph.connected_iff_forall_exists_adj`](../../Dinitz1976/Basic/Combinatorics/SimpleGraph/Cut.lean#L54) |
| a closed walk crosses a cut an even number of times | p. 291, the proper cuts of a plant | [`SimpleGraph.Walk.even_countP_crosses_iff`](../../Dinitz1976/Basic/Combinatorics/SimpleGraph/Cut.lean#L105) |
| each edge of a tree is a bridge | p. 296 | [`not_isCyclicEdge_of_isTree`](../../Dinitz1976/Parallel/Tree.lean#L217) and [`isBridge_of_not_isCyclicEdge`](../../Dinitz1976/Plants.lean#L253), from Mathlib's `SimpleGraph.isAcyclic_iff_forall_isBridge` |
| the Jordan curve theorem: a polygon has an inside and an outside | pp. 304–305 | ContinuumTheory's `exists_compl_range_circle_eq_union`, through PlaneGraphs' `SimpleGraph.PlaneDrawing.inside` |
| a cross-cut parts a Jordan domain into two, each bounded by the cross-cut and an arc of the boundary (the theorem on theta curves) | p. 305 | ContinuumTheory's `Janiszewski.IsCut.exists_isSplit` |

### Does the paper use each cited result correctly?

| Cited result | Where | Verdict |
| --- | --- | --- |
| the Pontryagin–Kuratowski theorem | p. 304 | correct: `K₅` and `K₃,₃` have two cycles with two common vertices, so a plant has no part homeomorphic to them (`no-kuratowski`) |

## 3. Errors and gaps in the paper

### E1. Graphs with one or two vertices (pp. 290–292)

The paper gives a cut with an empty side the weight `∞` ("Условимся считать, что если `V₁` или `V₂` пусто, то
`c(V₁, V₂) = ∞`", p. 290). When `G` has a single vertex its only cut is `(V, ∅)`, which then has the least weight and is
a minimum cut. So `G` has one minimum cut, and `n(n − 1)/2 = 0`: the bound on the number of minimum cuts fails. The claim
that a minimum cut is always proper (p. 291) fails too, since the removal of no edge leaves one component, not two.

The formalization asks that both sides of a minimum cut be nonempty. Then a graph with one vertex has no minimum cut,
and the theorems hold for it, the constructions of Sections 2 and 5 included (a system without cuts has one bundle,
the empty one), except those on the value of `c` ([`IsPlant.minWeight_eq`](../../Dinitz1976/Plants.lean#L503), [`constructedTree_cuts`](../../Dinitz1976/Parallel/Construction.lean#L151)), which assume two
vertices or more: the least weight of a cut of a graph with one vertex is not defined. On two vertices or more the two
definitions agree ([`WeightedGraph.isMinCut_iff_extCutWeight`](../../Dinitz1976/Cuts.lean#L172)).

Footnote 1 (p. 292) says that the graphs that attain the bound become cycles when parallel edges are merged. Two
vertices joined by edges attain it, and become a single edge. The formal statement counts this graph, and a single
vertex, as cycles. It adds the weights of parallel edges, and says nothing of loops, which belong to no cut: a triangle
with equal weights and a loop attains the bound too ([`number_eq_iff`](../../Dinitz1976/Number.lean#L497)).

### E2. The bundle of a vertex (p. 294)

"Будем считать, что вершина `v ∈ V` лежит в p-связке `S = S(v)`, если она лежит между любыми двумя разрезами из `S`",
and "каждая вершина `v ∈ V` лежит в некоторой p-связке, причем ровно в одной". For a bundle with a single cut the
condition is empty, so every vertex lies in it. On the path `a - b - c` with equal weights, the p-cuts are `({a}, {b, c})`
and `({a, b}, {c})`; the bundles `{({a}, {b, c})}` on the side of `a` and `{({a, b}, {c})}` on the side of `c` have one
cut each, and `b` lies in both: the uniqueness fails as printed ([`attributed_false`](../../Dinitz1976/Parallel/Path.lean#L129), for the system of these two
partitions).

The translation adds the rule that a vertex lies in a one-cut bundle determined by `R = (X, X̄)` and `X` when it is in
`X`, which makes the claim true. The formalization follows it: a vertex is attributed to a bundle when it is in none of
the sides that point away from the bundle, and each vertex is attributed to exactly one bundle
([`IsParallelSystem.existsUnique_attributed`](../../Dinitz1976/Parallel/System.lean#L461)). A bundle is the collection `S(X) ∪ R` of the original, determined by the
cut and the side: in the formalization, a set of sides (Section 6).

### E3. The tree `Δ` (p. 296)

"Утверждение. а) Построенный граф `Δ` является деревом, все ребра которого имеют вес `c(Δ) = c = c(G)`. б) … ■" The
statement is closed without a proof; the paragraph that follows proves the statement on the structure of the p-cuts
of p. 293, and assumes (a). Both parts hold. An edge of `Δ` joins the two bundles of a p-cut, and is the only edge
between the bundles on the two sides of that cut, so it is on no cycle; and the edges of `G` routed through it are those
of the p-cut, whose weight is `c` ([`constructedTree_isTree`](../../Dinitz1976/Parallel/Construction.lean#L123)). The equality `c(Δ) = c(G)` also needs an edge of `Δ`, that
is, a p-cut, since a tree with one vertex has no cut with nonempty sides. That `G` has one follows from the theorem on
crossing minimum cuts, which comes later (E4; [`constructedTree_cuts`](../../Dinitz1976/Parallel/Construction.lean#L151)).

### E4. The p-cuts that neighbor a t-cut (p. 296)

"Выделим в ней все разрезы, соседние с `R` (с обеих сторон). Можно проверить, что эти p-разрезы образуют p-связку
(`S`)." A bundle has a cut, so this needs a p-cut, and that a graph with a t-cut has one is not said. It follows from the
theorem on crossing minimum cuts, which comes on the next page: two vertices that a minimum cut separates are separated
by a p-cut. The same argument gives neighboring p-cuts on both sides of `R` ([`WeightedGraph.IsTCut.exists_neighbors`](../../Dinitz1976/Internal.lean#L201)).
The equality `c(Δ) = c(G)` of p. 296 needs a p-cut too (E3).

### E5. The theorem on crossing minimum cuts (p. 297)

The original prints "Если `R' = (X, X̄)` и `R'' (Y, Ȳ)`: минимальные разрезы графа и `X ∩ Y ≠ ∅`, то
`R = (X ∪ Y, X̄ ∪ Ȳ)`: также минимальный разрез": the hypothesis `X̄ ∩ Ȳ ≠ ∅` is missing, and the conclusion has
`X ∪ Y` for `X ∩ Y`, so that the printed pair is not a partition unless `X = Y`. As printed the theorem is false under
either reading of the conclusion: on the path `a - b - c` with equal weights, `X = {a, b}` and `Y = {b, c}` are sides of
minimum cuts and `X ∩ Y = {b}` is not empty, but the cut `({b}, {a, c})` has twice the least weight, and `X ∪ Y` is the
whole set ([`crossing_false`](../../Dinitz1976/Quadrangle.lean#L196)). The proof of the proposition on classes (p. 298) applies it as "разрез
`(X ∩ Y, X̄ ∪ Ȳ)` минимален" to transversal cuts, and the theorem follows from the lemma on a quadrangle, which needs the
four corners. The closest correct form adds `X̄ ∩ Ȳ ≠ ∅` and has `X ∩ Y`; it is the one the formalization proves
([`crossing`](../../Dinitz1976/Quadrangle.lean#L130)).

### E6. The footnote on systems of partitions (p. 297, footnote 3)

"Ниже фактически доказывается, что для множества `V` и системы его разбиений, для которой верна теорема о пересечении,
структурный граф представляет собой растение." The conclusion is read as the existence of a plant and a map that
represent the system as in (a) and (b) of the main result. The premise is that the theorem on crossing minimum cuts is
true for the system, and that theorem is misprinted (E5), so the literal premise and the corrected one differ.

- **The literal premise**: if `X` and `Y` are sides of partitions of the system and `X ∩ Y ≠ ∅`, then `(X ∪ Y, X̄ ∪ Ȳ)` is a
  partition of the system. This pair is a partition only when `X = Y`. A side of one partition meets a side of any other,
  so a system with this property has at most one partition, and the footnote holds for it trivially.
- **The corrected premise**: if also `X̄ ∩ Ȳ ≠ ∅`, then `(X ∩ Y, X̄ ∪ Ȳ)` is a partition of the system. This is the property of
  the minimum cuts that the paper proves and uses, and the one that [`IsCrossingSystem`](../../Dinitz1976/Systems.lean#L26) states. With it the footnote is false.

The counterexample for the corrected premise is the system of all the partitions of a set of four elements into two
nonempty sets. When `X ∩ Y` and `X̄ ∩ Ȳ` are not empty, `X ∩ Y` is a nonempty set with a nonempty complement, so it is a side of a
partition of the system. But the seven partitions cannot be the images of the proper cuts of a plant: these are arcs in a
cyclic order of the elements, and there are at most six such partitions of four elements. The system does not satisfy
the literal premise: for `X = {0, 1}` and `Y = {1, 2}`, the printed pair is `({0, 1, 2}, {0, 2, 3})`, whose sets share `0`
and `2`. The Lean theorem thus refutes the footnote under the corrected premise, not under the literal one ([`fn3_false`](../../Dinitz1976/Systems.lean#L642)).

The proof of the paper uses more than the theorem on crossing minimum cuts. By the lemma on a quadrangle, the opposite
corners of two transversal minimum cuts are not joined by an edge, so the partition
`((X ∩ Y) ∪ (X̄ ∩ Ȳ), (X ∩ Ȳ) ∪ (X̄ ∩ Y))` has the weight `2c` and is not a minimum cut. With this condition the footnote
is true: a system of partitions of a finite set that satisfies the corrected theorem, and in which this partition is not
in the system when `(X, X̄)` and `(Y, Ȳ)` are transversal partitions of the system, is represented by a plant
([`IsCrossingSystem.exists_plant`](../../Dinitz1976/Systems.lean#L531)). The condition is also necessary ([`Represents.opposite_notMem`](../../Dinitz1976/Systems.lean#L598)). Dinitz and Nutov
prove this characterization (Section 10).

### E7. The proof of the theorem on cycle (pp. 299–301)

- "Вначале возьмем в `G_S` произвольную пару трансверсальных t-разрезов" (p. 300): that there is such a pair is not
  said. The image in `G_S` of the given internal t-cut is a t-cut of `G_S`, so it is transversal to a minimum cut of
  `G_S`, which is a t-cut of `G_S` too.
- "Так как `c(R) = c`, то отсюда следует, что `R` разбивает не более двух классов" (p. 300). This also needs that the
  weight between the two parts of each separated class `D` is `c/2`. The lemma on a quadrangle gives it for `R` and
  `R_D`, which are transversal because `R` also separates `A`, a class outside of `D`.
- The new partition is a `c`-cycle only if no edge joins `A₁` and `C`, which the text does not say (Figure 7 draws
  none). It follows from `c(A, C) = c/2 = c(A₂, C)`.
- The proof applies the lemma on a quadrangle in `G_S` with the value `c` of `G`. The two least weights are equal
  because every cut of `G_S` is a cut of `G`, and a cut of the bundle is a minimum cut of both ([`shrunkGraph_minWeight`](../../Dinitz1976/Cycle/Shrink.lean#L192)).
- "Поскольку в `G_S` нет p-разрезов, отличных от одновершинных разрезов, то `R_A`: t-разрез" (p. 300) also needs
  two vertices outside `A`, which holds because the cyclic partition has four classes or more.

The theorem holds, and the formal proof fills these steps along the paper's lines.

### E8. The structural graph `Γ` and Section 6 (pp. 301–303)

- "Можно показать, что стягивание нециклического ребра не нарушает свойства графа быть растением" (p. 301): no
  argument. It holds (`contract-plant`).
- "Отметим, что отображение `φ` сохраняет взаимную параллельность (трансверсальность) m-разрезов" (p. 303): no
  argument. It needs that each of the four corners of two transversal proper cuts of `Γ` contains a vertex in the image of
  `φ`. This holds: the corners are arcs of one cycle, and each vertex of the cycle carries the nonempty side of a p-cut
  (`phi-pt`).
- "Теперь оба свойства отображения `φ`, входящие в формулировку основного результата, легко следуют из всего
  изложенного" (p. 303): the deduction is left to the reader. The formal proof derives them from the graph `Γ'`, of
  which `Γ` is a contraction (Section 7).

### E9. The proof of the theorem on circumference disposition (pp. 303–306)

- The regular representation (pp. 304–305). A chord of the cycle `C` drawn inside it, an edge between two vertices of
  `C`, is not mentioned; property I excludes it, as it excludes components joined to two vertices. The small region
  `Ω_i` outside `C` must also lie outside every cycle through `x` that has nothing inside, or that cycle becomes bad;
  such a choice exists, next to an edge of `C`. With it the moved components keep their drawings and the number of bad
  cycles is `k − 1`, as the paper says. "Соответствующим образом ее деформируя" (deforming it accordingly) has no
  argument, and no meaning for straight-line drawings: the formal proof redraws each component inside `Ω_i` (Section 7).
- The thickening (p. 305). That the boundary of the region `Ω` is one polygon `M`, with one side for each cyclic edge
  and two for each other edge, is not argued: it needs the graph connected and the representation regular, so that the
  bounded faces are the insides of the cycles.
- "Ему будет соответствовать разбиение области `Ω` на две связные части, а также разбиение на две части
  многоугольника `M`" (p. 305): no argument, and that the two parts of `M` are arcs, and that all the points of one
  vertex lie on the same part, are not said. The formal proof cuts `Ω` along a cross-cut through the edges of the cut,
  and applies the theorem on theta curves.

### E10. Misprints of the original

| Place | Printed | Read |
| --- | --- | --- |
| p. 290 | "(рис. 1б)" | the panel `Γ` of Figure 1, which has the panels `G` and `Γ` |
| p. 291 | "`ρ = V' → V`" | `ρ : V' → V` |
| p. 297, proof of the lemma on a quadrangle | "в силу `c(A_i, A_j) ⩽ 0`" | `c(A_i, A_j) ⩾ 0` |
| p. 297, proof of the lemma on a quadrangle | "`d = d − c = c/2`" | `d = c − d = c/2` |
| p. 297, theorem on crossing minimum cuts | "`R'' (Y, Ȳ)`" | `R'' = (Y, Ȳ)`; the rest of the statement in E5 |
| p. 301, remark on `G_S` | "цикл `C_S`" | the cycle `G_S` |
| p. 301 | "p-связка `S` содержит t-разрезы" | has internal t-cuts |
| p. 304 | "`R = (V₁, V₂) ∈ M(G̃)`" | `M(G)` |

### The translation

The audit compared the translation with the original page by page. The translation leaves out the end of Section 5
(the contraction of `Γ'` into `Γ` and the map `φ`, pp. 301–302), Sections 6 and 7 (pp. 302–306), footnote 4 and the
figures. It adds:

- "finite" graphs (p. 290; the original's graphs are finite implicitly: `n` is their number of vertices);
- a footnote defining a cactus (each edge on exactly one simple cycle), which the original does not define
  ([`isPlant_of_isTree_or_cactus`](../../Dinitz1976/Plants.lean#L161) reads "cactus" this way);
- the reason "(since `c` is positive)" for "a minimum cut is always proper" (p. 291);
- "(maximal)" and "determined by a p-cut and one of the two sets `X`, `X̄`" in the definition of a bundle (p. 294): the
  original defines the bundle as `S(X) ∪ R` and claims no maximality. The translation's claim that pairwise neighboring
  cuts lie in one bundle ([`IsParallelSystem.exists_bundle_of_pairwise`](../../Dinitz1976/Parallel/System.lean#L380)) is true, and is formalized as the
  translation's;
- the rule for a bundle with one cut (E2);
- the heading "Proof." after the statement on `Δ` (p. 296), which attaches the proof of the statement on p-cuts to it;
- "(minimum)" in the claims on the cuts of `G_S`, and "strictly" in the proof on classes;
- "close to" in the complexity of the algorithm (the original says of order `np`).

It changes the theorem on crossing minimum cuts: it corrects the conclusion to `X ∩ Y` and adds the second condition,
misprinted "`X ∩ Y ≠ ∅ ≠ Ȳ ∩ Ȳ`".

| Place in the translation | Printed | Original |
| --- | --- | --- |
| p. 1 | "(an edges contained in no cycle)" | an edge |
| p. 2, main result (a) | "for `v₁, v₂ ∈ V(Γ)`, `φ(v₁) = φ(v₂)` holds if and only if" | "вершины `v₁` и `v₂`", vertices of `G` |
| p. 4 | "minimum-weigh cuts" | "трансверсальных t-разреза" |
| p. 4, proof of the lemma on a quadrangle | "`½ Σᵢ R(Aᵢ) = 2ĉ`" | `½ Σ c(R_{A_i}) = 2c` |
| p. 4, theorem on crossing minimum cuts | "`X ∩ Y ≠ ∅ ≠ Ȳ ∩ Ȳ`" | the second condition is the translator's (E5) |
| p. 5 | "possible parallel edge" | parallel edges |
| p. 5 | "When there are several partitions of this sort" | one partition is refined |
| p. 5 | "an arbitrary pair of interior t-cuts" | "пару трансверсальных t-разрезов", a transversal pair |
| pp. 5 and 6 | "interior t-cut" | "внутри p-связки `S` есть t-разрезы": internal t-cuts |
| p. 6, end of the proof of the theorem on cycle | "a partition of `V(G)`" | "разбиение множества `V(G_S)`" |
| p. 6, construction of `Γ'` | "the corresponding vertices `x_{S'}` are connected in the cycle `G_S`" | "соответствующие им вершины цикла `G_S`" |

## 4. Missing hypotheses

| Where | Missing hypothesis | Counterexample without it | In the formalization |
| --- | --- | --- | --- |
| number of minimum cuts, "a minimum cut is always proper" | two vertices or more, when a cut with an empty side has the weight `∞` | a single vertex (E1) | none needed: the sides of a minimum cut are nonempty |
| the bundle of a vertex | a rule for the bundles with one cut | the path with three vertices (E2) | the translation's rule, in [`Attributed`](../../Dinitz1976/Parallel/System.lean#L54) |
| theorem on crossing minimum cuts | `X̄ ∩ Ȳ ≠ ∅`, and `X ∩ Y` for `X ∪ Y` | the path with three vertices (E5) | `h₂` in [`crossing`](../../Dinitz1976/Quadrangle.lean#L130) |
| footnote 3 on systems of partitions, with the theorem on crossing minimum cuts corrected | the partition into the unions of opposite corners is not in the system | all the partitions of four elements (E6) | `hdiag` in [`IsCrossingSystem.exists_plant`](../../Dinitz1976/Systems.lean#L531) |

## 5. Redundant hypotheses

| Result | Hypothesis that is not needed | Lean |
| --- | --- | --- |
| structure of the system of p-cuts, and the constructed tree (pp. 293 and 296) | the weights are positive | left out in the library ([`pcuts_structure`](../../Dinitz1976/Parallel/Construction.lean#L175), [`constructedTree_isTree`](../../Dinitz1976/Parallel/Construction.lean#L123)), kept in the Challenge |
| structure of the system of p-cuts (p. 293) | the graph is connected | kept: the paper's proof, through the constructed tree, uses it. The statement follows without it from footnote 2 ([`IsParallelSystem.exists_tree`](../../Dinitz1976/Parallel/Tree.lean#L304)) |
| lemma on a quadrangle, crossing minimum cuts, the classes of the p-cuts (pp. 297–298) | the graph is connected | left out in the library and in the Challenge |
| lemma on a quadrangle, crossing minimum cuts (p. 297) | the set of vertices is finite | left out in the library and in the Challenge |
| the p-cuts and the t-cuts of `G_S` (p. 299), "every t-cut is internal for one bundle" (p. 296) | positive weights, connectedness | left out in the library |

## 6. How the formalization reads the paper

- **Graphs.** A graph `G` is a `WeightedGraph V E`: a type `V` of vertices, a type `E` of edges, the pair of ends of each
  edge and its real weight. Parallel edges and loops are allowed; footnote 1 speaks of parallel edges. The theorems
  assume that `V` and `E` are finite (the original's graphs are finite implicitly, the translation says so), that the
  graph is connected and that the weights are positive.
- **Cuts.** A cut is given by one side `X`, the other being its complement. Where cuts are counted or mapped, a cut is the
  unordered pair of its sides, `s(X, Xᶜ)`, so that `(X, X̄)` and `(X̄, X)` are one cut.
- **Minimum cuts** have nonempty sides (E1). A **proper cut** is one the removal of whose edges leaves exactly two
  connected components.
- **Neighboring cuts** (p. 294): no cut other than `R` and `R'` lies between them. Read with `⊂` as inclusion, the
  definition of a cut between `R` and `R'` would count `R` and `R'` themselves, and no two cuts would neighbor.
- **Bundles** are sets of sides: for each cut of the bundle, the side that points away from it (E2). A vertex is attributed
  to a bundle when it is in none of these sides, the translation's rule.
- **Plants** are simple graphs, so that a simple cycle has three vertices or more, and connected. The weights `c` and
  `c/2` are put on their edges by [`cPlant`](../../palomar/Dinitz1976/Challenge.lean#L139). The paper's constructions give such graphs: a bundle with an internal t-cut
  has at least four cuts.
- **The map of cuts** `ρ*` is [`pullCut`](../../palomar/Dinitz1976/Challenge.lean#L123). In (b) of the main result, `φ*` maps the set of proper cuts of `Γ` onto the set
  of minimum cuts of `G`: the image is equal to this set.
- **The structural graphs.** `Γ'` of Section 5 has the unlabeled bundles and the vertices `x_{S,S'}` as its vertices
  ([`structuralGraphOf`](../../Dinitz1976/Structural/Graph.lean#L66)). It is defined directly, and [`structuralGraph_from_insertedTree`](../../Dinitz1976/Structural/Inserted.lean#L234) proves that it is the graph that
  the paper obtains from the tree `Δ'` by removing the stars of the labeled vertices. `Γ` is the contraction of the edges
  `[x_{S,S'}, x_{S'}]` and `[x_{S,S'}, x_{S',S}]` of `Γ'` ([`gammaOf`](../../Dinitz1976/Structural/Gamma.lean#L67)), and `φ = φ'∘ψ` ([`gammaPhi`](../../Dinitz1976/Structural/Gamma.lean#L382)), as on pp. 301–302.
  "In the order in which the corresponding vertices of the cycle `G_S` lie" is read as the relation of being joined by
  an edge in `G_S`.
- **"An almost one-to-one correspondence"** (p. 291) has no precise statement. The formalization proves that `Γ` gives
  each t-cut once and each p-cut at most twice ([`main_result_almost_injective`](../../Dinitz1976/Structural/Main.lean#L504)).
- **Systems of parallel partitions.** Section 2 is proved for a finite system of parallel partitions of a set
  ([`IsParallelSystem`](../../Dinitz1976/Parallel/System.lean#L26)), as footnote 2 says, and applied to the p-cuts.
- **The constructed tree** of p. 295 is built from the graph as the paper does, by routing each edge along the bundles
  between its ends ([`constructedTree`](../../Dinitz1976/Parallel/Construction.lean#L31)), and is equal to the graph whose vertices are the bundles and whose edges are the
  p-cuts ([`constructedTree_edges`](../../Dinitz1976/Parallel/Construction.lean#L137)).
- **Plane representations** (pp. 304–305) are straight-line drawings (`SimpleGraph.PlaneDrawing` of the package
  PlaneGraphs): distinct points for the vertices, the segment between the ends for each edge, two segments meeting only in
  a common end. Every planar graph has one (Fáry, Wagner), and the paper's steps, moving a component into a small region
  and thickening the drawing into a polygonal region, need tame curves. The inside of a cycle is the bounded component of
  the complement of its polygon, by the Jordan curve theorem (ContinuumTheory). A representation is regular when no point of
  the drawing lies inside a cycle.
- **The region `Ω` and the polygon `M`** (p. 305). `M` is the contour at distance `ε` of a regular drawing: an offset
  segment on the outer side of each edge of a cycle, two for each other edge, joined at each vertex by the point where
  two offset lines meet or by an arc of radius `ε`; `Ω` is `M` with its inside ([`thickRegion`](../../Dinitz1976/Circumference/Thick.lean#L40)). The paper takes `Ω` as the
  closed `ε`-neighbourhood of the drawing with the insides of the cycles, "some curvature near the vertices neglected";
  the formalization does not prove that the two regions coincide, and uses `Ω` only through `M`.
- **Circumference disposition.** The vertices are distinct points of the circle `AddCircle 1`, and the sides of a minimum
  cut are the sets of vertices on the two open arcs between two points of the circle.
- **The number of minimum cuts.** The cycle with `n` vertices is `weightedCycle n w`. For `n = 2` it has two parallel
  edges and for `n = 1` a loop, and it attains the bound for every `n ≥ 1`. In footnote 1 the graphs that attain the bound
  are described by a numbering of the vertices by `ℤ/n`: the total weight between two distinct vertices is the same
  positive number for consecutive vertices and `0` for the others. Loops are unrestricted, since they belong to no cut.
- **Systems with the crossing property.** Footnote 3 speaks of a system "для которой верна теорема о пересечении". The
  theorem is taken in its corrected form ([`IsCrossingSystem`](../../Dinitz1976/Systems.lean#L26)), not as printed (E5, E6).

Three statements are corrected: the theorem on crossing minimum cuts (E5) and the bundle of a vertex (E2), each with a
theorem that refutes the printed form, and the footnote on systems of partitions (E6), with a theorem that refutes it for
the corrected crossing property.

## 7. Departures from the paper's proofs

The proofs follow the original's where it gives one. The gaps of its proofs are filled along its lines (E3, E4, E7, E8, E9).
The departures, each forced by the reason given:

| Result | The paper's argument | The formalization's | Why |
| --- | --- | --- | --- |
| the Pontryagin–Kuratowski theorem, as the paper uses it (p. 304) | cited | the case of plants is proved by a direct construction, a regular drawing of a cactus inside a wedge (PlaneGraphs); the hypotheses on subdivisions of `K₅` and `K₃,₃` are not used | a cited result is proved by the shortest sound route; its general form is far beyond what the paper needs |
| the regular representation (`regular`, pp. 304–305) | each component inside a bad cycle is moved, "deforming it accordingly", into a small region outside the cycle | the component is drawn anew in a thin wedge at its vertex, by the construction above; the induction on the number of bad cycles is proved for every plane drawing | a straight-line drawing cannot be deformed; the redrawn component has no bad cycle, so the count drops by one or more |
| the reduction (`circumference-reduction`, pp. 303–304) | the vertices of `φ⁻¹(v)` in a small interval around the point of `v`, "up to a small change" of the arcs | the interval starts at the point of `v` and is shorter than the distance of every point to the ends of the arcs, so that no change is needed | the paper's "small change" is not made precise |
| the region `Ω` (`thick`, p. 305) | the closed `ε`-neighbourhood with the insides of the cycles, curvature neglected | the region bounded by the contour `M` (Section 6) | the paper's region is an approximation; its boundary is what the proof uses |

The original has no proof of the following claims, and the arguments are the formalization's.

| Claim | What the paper says | The formalization's argument |
| --- | --- | --- |
| footnote 1 (p. 292) | "Используя теорему и ее доказательство, данное ниже, можно показать" | at equality, every two gaps give a minimum cut. For four vertices or more, the lemma on a quadrangle, applied to the cuts of `{i, i + 1}` and `{i − 1, i}`, gives the weights between the vertices; for three, the cuts of the single vertices give them |
| the footnote on systems of partitions, corrected (p. 297) | "Ниже фактически доказывается" | the proof of the theorem on cycle without weights: the four corners of two transversal partitions are refined to a cyclic partition of the set whose classes no partition of the system crosses; then Section 5 applies |
| that `Δ` is a tree whose edges have the weight `c` (p. 296) | the statement is closed without a proof (E3) | each edge of `Δ` is the only edge between the bundles on the two sides of its p-cut, so it is on no cycle; the edges of `G` routed through it are those of the p-cut |
| contracting edges on no cycle keeps a plant (p. 301) | "Можно показать" | a cut characterization of plants and a count of the edges of a cycle at a vertex ([`isPlant_contract`](../../Dinitz1976/Contraction.lean#L388)) |
| properties (a) and (b) for `Γ` (p. 303) | "легко следуют из всего изложенного" | from those of `Γ'`, of which `Γ` is a contraction, through the correspondence of their proper cuts |
| `φ*` preserves transversality (p. 303) | "Отметим" | a corner of two transversal proper cuts of a plant is a proper cut, so its preimage is a minimum cut and not empty |
| the boundary of `Ω` and the two parts of a cut (p. 305) | no argument (E9) | `M` is a simple closed curve; a cross-cut through the edges of the cut, with the theorem on theta curves |
| the claims stated without an argument, or with "легко показать", "нетрудно доказать", "можно доказать", "очевидно" | no argument | direct proofs, by the definitions |

The theorem on circumference disposition has a second, shorter proof in the library, [`circumference_of_traversal`](../../Dinitz1976/Circumference.lean#L86), outside the
chain of the paper's proofs (Section 11).

## 8. What each result depends on

Each result depends only on the standard axioms. The table gives the claims of the paper that each formal proof uses,
by their labels, and the result from prior work that it uses: the Pontryagin–Kuratowski theorem, in the case of plants
(Section 2), through the proof of the theorem on circumference disposition.

| Result | Label | Lean | Results of the paper used | Results from prior work used |
| --- | --- | --- | --- | --- |
| A minimum cut is proper (pp. 290, 291) | `min-proper` | [`WeightedGraph.IsMinCut.isProperCut`](../../Dinitz1976/Cuts.lean#L301) | none | none |
| Convention on empty sides (p. 290) | `min-convention` | [`WeightedGraph.isMinCut_iff_extCutWeight`](../../Dinitz1976/Cuts.lean#L172) | none | none |
| Plants, I and II (p. 290) | `plant-equiv` | [`isPlant_iff_edgeInOneCycle`](../../Dinitz1976/Plants.lean#L56) | none | none |
| Trees and cactuses are plants (p. 290) | `plant-generalizes` | [`isPlant_of_isTree_or_cactus`](../../Dinitz1976/Plants.lean#L161) | `plant-equiv` | none |
| Proper cuts of a plant (p. 291) | `plant-cuts` | [`IsPlant.isProperCut_iff`](../../Dinitz1976/Plants.lean#L375) | `plant-equiv` | none |
| Proper cuts of a plant, one edge (p. 291) | `plant-cuts-one` | [`IsPlant.existsUnique_cut_one`](../../Dinitz1976/Plants.lean#L417) | none | none |
| Proper cuts of a plant, two edges (p. 291) | `plant-cuts-two` | [`IsPlant.existsUnique_cut_two`](../../Dinitz1976/Plants.lean#L427) | `plant-equiv` | none |
| Least weight in a plant (p. 291) | `plant-min-weight` | [`IsPlant.minWeight_eq`](../../Dinitz1976/Plants.lean#L503) | `min-proper`, `plant-cuts` | none |
| Minimum cuts of a plant (p. 291) | `plant-min` | [`IsPlant.minCuts_eq`](../../Dinitz1976/Plants.lean#L521) | `plant-min-weight`, `plant-cuts`, `min-proper` | none |
| Main result (p. 291) | `main` | [`main_result`](../../Dinitz1976/Structural/Main.lean#L495) | `fictitious`, `attributed`, `gamma`, `main-proof` | none |
| Almost one-to-one (p. 291) | `almost` | [`main_result_almost_injective`](../../Dinitz1976/Structural/Main.lean#L504) | `fictitious`, `attributed`, `two-bundles`, `shared-cut`, `internal-tcut`, `plant-cuts`, `tree`, `plant-equiv`, `gs-tcuts`, `plant-min-weight`, `min-proper`, `cycle`, `internal-both`, `gamma`, `main-proof` | none |
| Circumference disposition (p. 292) | [`circumference`](../../Dinitz1976/Circumference.lean#L166) | [`circumference`](../../Dinitz1976/Circumference.lean#L166) | `circumference-reduction`, `pick` | [`External.Kuratowski1930.nonempty_planeDrawing`](../../Dinitz1976/External/Kuratowski1930/Planar.lean#L31) |
| Circumference disposition by a closed walk around the plant, another argument | none | [`circumference_of_traversal`](../../Dinitz1976/Circumference.lean#L86) | `plant-cuts`, `plant-equiv`, `main` | none |
| Number of minimum cuts, bound (p. 292) | `number` | [`number_le`](../../Dinitz1976/Number.lean#L174) | [`circumference`](../../Dinitz1976/Circumference.lean#L166) | [`External.Kuratowski1930.nonempty_planeDrawing`](../../Dinitz1976/External/Kuratowski1930/Planar.lean#L31) |
| Number of minimum cuts, cycle (p. 292) | `number-attained` | [`number_weightedCycle`](../../Dinitz1976/Number.lean#L227) | `number` | [`External.Kuratowski1930.nonempty_planeDrawing`](../../Dinitz1976/External/Kuratowski1930/Planar.lean#L31) |
| Footnote 1 (p. 292) | `fn1` | [`number_eq_iff`](../../Dinitz1976/Number.lean#L497) | [`circumference`](../../Dinitz1976/Circumference.lean#L166), [`quadrangle`](../../Dinitz1976/Quadrangle.lean#L19), `number-attained` | [`External.Kuratowski1930.nonempty_planeDrawing`](../../Dinitz1976/External/Kuratowski1930/Planar.lean#L31) |
| System of p-cuts (p. 293) | `pcuts` | [`pcuts_structure`](../../Dinitz1976/Parallel/Construction.lean#L175) | `pcuts-construction-a`, `attributed`, `psi-star`, `two-bundles`, `shared-cut` | none |
| Footnote 2 (p. 293) | `fn2` | [`IsParallelSystem.exists_tree`](../../Dinitz1976/Parallel/Tree.lean#L304) | `attributed`, `tree`, `psi-star` | none |
| A cut separates one side only (p. 294) | `not-both` | [`IsParallelSystem.not_separate_both`](../../Dinitz1976/Parallel/System.lean#L321) | none | none |
| Cuts of a bundle (p. 294) | `neighboring` | [`IsParallelSystem.neighboring_of_mem_branches`](../../Dinitz1976/Parallel/System.lean#L327) | none | none |
| Bundles are canonical (p. 294) | `canonical` | [`IsParallelSystem.branches_eq_of_mem`](../../Dinitz1976/Parallel/System.lean#L350) | `neighboring` | none |
| Neighboring cuts are in one bundle, the translation's addition (p. 294) | `maximal-in-bundle` | [`IsParallelSystem.exists_bundle_of_pairwise`](../../Dinitz1976/Parallel/System.lean#L380) | none | none |
| Attributed vertices, between any two cuts (p. 294) | `attributed-between` | [`attributed_iff_between`](../../Dinitz1976/Parallel/System.lean#L503) | none | none |
| Attributed vertices (p. 294) | `attributed` | [`IsParallelSystem.existsUnique_attributed`](../../Dinitz1976/Parallel/System.lean#L461) | none | none |
| Attributed vertices, false as printed in the original (p. 294) | `attributed-false` | [`attributed_false`](../../Dinitz1976/Parallel/Path.lean#L129) | none | none |
| A bundle without vertices (p. 294) | `empty-bundle` | [`exists_isBundle_forall_not_attributed`](../../Dinitz1976/EmptyBundle.lean#L40) | none | none |
| Shared cut of two bundles (p. 294) | `shared-cut` | [`IsParallelSystem.shared_cut_unique`](../../Dinitz1976/Parallel/System.lean#L513) | none | none |
| Two bundles of a cut (p. 294) | `two-bundles` | [`IsParallelSystem.bundles_of_cut`](../../Dinitz1976/Parallel/System.lean#L541) | none | none |
| Chain of p-cuts (p. 295) | [`chain`](../../Dinitz1976/Parallel/System.lean#L563) | [`IsParallelSystem.chain_total`](../../Dinitz1976/Parallel/System.lean#L566) | none | none |
| Chain, consecutive cuts (p. 295) | `chain-consecutive` | [`IsParallelSystem.chain_consecutive`](../../Dinitz1976/Parallel/System.lean#L577) | `canonical` | none |
| Chain, ends (p. 295) | `chain-ends` | [`IsParallelSystem.chain_ends`](../../Dinitz1976/Parallel/System.lean#L587) | none | none |
| The structural graph of parallel cuts is a tree (p. 296) | `tree` | [`IsParallelSystem.structuralTree_isTree`](../../Dinitz1976/Parallel/Tree.lean#L164) | `two-bundles` | none |
| Constructed tree, (a) (p. 296) | `pcuts-construction-a` | [`constructedTree_isTree`](../../Dinitz1976/Parallel/Construction.lean#L123) | `two-bundles`, `shared-cut`, `tree` | none |
| Constructed tree, (b) (p. 296) | `pcuts-construction-b` | [`constructedTree_edges`](../../Dinitz1976/Parallel/Construction.lean#L137) | `two-bundles`, `shared-cut` | none |
| Proper cuts of a tree (p. 296) | `tree-one-edge` | [`isProperCut_iff_of_isTree`](../../Dinitz1976/Parallel/Tree.lean#L221) | `plant-cuts` | none |
| Cuts of a tree (p. 296) | `pcuts-tree-cuts` | [`tree_cuts`](../../Dinitz1976/Parallel/Tree.lean#L337) | `tree-one-edge`, `plant-min`, `plant-min-weight`, `plant-cuts`, `min-proper` | none |
| Cuts of the constructed tree (p. 296) | `pcuts-constructed-cuts` | [`constructedTree_cuts`](../../Dinitz1976/Parallel/Construction.lean#L151) | `pcuts-construction-a`, [`crossing`](../../Dinitz1976/Quadrangle.lean#L130), `two-bundles`, `pcuts-tree-cuts`, `plant-min-weight` | none |
| The map of cuts to the tree (p. 296) | `psi-star` | [`IsParallelSystem.psi_star`](../../Dinitz1976/Parallel/Tree.lean#L286) | `attributed`, `two-bundles`, `tree-one-edge`, `tree` | none |
| Cuts that neighbor a parallel cut (p. 296) | `internal` | [`IsParallelSystem.internal`](../../Dinitz1976/Internal.lean#L135) | none | none |
| Internal t-cuts (p. 296) | `internal-tcut` | [`existsUnique_isInternal`](../../Dinitz1976/Internal.lean#L191) | `internal` | none |
| Neighbors of a t-cut on both sides (p. 296) | `internal-both` | [`WeightedGraph.IsTCut.exists_neighbors`](../../Dinitz1976/Internal.lean#L201) | [`crossing`](../../Dinitz1976/Quadrangle.lean#L130) | none |
| Lemma on a quadrangle (pp. 296, 297) | [`quadrangle`](../../Dinitz1976/Quadrangle.lean#L19) | [`quadrangle`](../../Dinitz1976/Quadrangle.lean#L19) | none | none |
| Crossing minimum cuts (p. 297) | [`crossing`](../../Dinitz1976/Quadrangle.lean#L130) | [`crossing`](../../Dinitz1976/Quadrangle.lean#L130) | [`quadrangle`](../../Dinitz1976/Quadrangle.lean#L19) | none |
| Crossing minimum cuts, false as printed in the original (p. 297) | `crossing-false` | [`crossing_false`](../../Dinitz1976/Quadrangle.lean#L196) | none | none |
| Footnote 3, corrected (p. 297) | `fn3` | [`IsCrossingSystem.exists_plant`](../../Dinitz1976/Systems.lean#L531) | `internal`, `attributed`, `two-bundles`, `shared-cut`, `tree`, `plant-equiv`, `plant-cuts` | none |
| Footnote 3, the condition is necessary (p. 297) | `fn3-necessary` | [`Represents.opposite_notMem`](../../Dinitz1976/Systems.lean#L598) | `plant-cuts`, `plant-equiv` | none |
| Footnote 3, false for the corrected crossing property (p. 297) | `fn3-false` | [`fn3_false`](../../Dinitz1976/Systems.lean#L642) | `fn3-necessary` | none |
| Main result by footnote 3, another argument | none | [`main_result_of_exists_plant`](../../Dinitz1976/Systems.lean#L696) | [`crossing`](../../Dinitz1976/Quadrangle.lean#L130), `fn3`, [`quadrangle`](../../Dinitz1976/Quadrangle.lean#L19) | none |
| Classes partition the vertices (p. 298) | `classes-partition` | [`isPartition_cutClass`](../../Dinitz1976/Quadrangle.lean#L273) | none | none |
| Classes of the p-cuts (p. 298) | [`classes`](../../palomar/Dinitz1976/Challenge.lean#L245) | [`isCutClass_pCut_iff`](../../Dinitz1976/Quadrangle.lean#L327) | [`crossing`](../../Dinitz1976/Quadrangle.lean#L130) | none |
| Least weight in G_S (p. 299) | `gs-weight` | [`shrunkGraph_minWeight`](../../Dinitz1976/Cycle/Shrink.lean#L192) | none | none |
| p-cuts of G_S (p. 299) | `gs-pcuts` | [`shrunkGraph_isPCut_iff`](../../Dinitz1976/Cycle/Shrink.lean#L248) | `gs-transversal` | none |
| Transversality in G_S (p. 299) | `gs-transversal` | [`transversal_unshrink`](../../Dinitz1976/Cycle/Shrink.lean#L202) | none | none |
| t-cuts of G_S (p. 299) | `gs-tcuts` | [`shrunkGraph_isTCut_iff`](../../Dinitz1976/Cycle/Shrink.lean#L299) | `gs-transversal` | none |
| Theorem on cycle (p. 299) | `cycle` | [`cycle_theorem`](../../Dinitz1976/Cycle/Theorem.lean#L92) | `internal-both`, `gs-pcuts`, `gs-weight`, `gs-tcuts`, [`quadrangle`](../../Dinitz1976/Quadrangle.lean#L19) | none |
| Remark on the t-cuts of G_S (p. 301) | `cycle-remark` | [`cycle_remark`](../../Dinitz1976/Cycle/Theorem.lean#L157) | `internal-both`, `min-proper`, `gs-weight`, `plant-equiv`, `plant-cuts`, `cycle`, `gs-pcuts` | none |
| The tree with inserted vertices (p. 301) | `inserted-tree` | [`IsParallelSystem.insertedTree_isTree`](../../Dinitz1976/Structural/Inserted.lean#L138) | `tree`, `two-bundles` | none |
| The structural graph from this tree (p. 301) | `gamma-construction` | [`structuralGraph_from_insertedTree`](../../Dinitz1976/Structural/Inserted.lean#L234) | none | none |
| The structural graph Γ' is a plant (p. 301) | `gamma-prime` | [`structuralGraphOf_isPlant`](../../Dinitz1976/Structural/Main.lean#L107) | `gs-tcuts`, `plant-cuts`, `plant-min-weight`, `min-proper`, `plant-equiv`, `cycle`, `internal-both`, `two-bundles`, `shared-cut`, `tree` | none |
| The structural graph Γ' represents the minimum cuts (pp. 291, 301) | `structural-main-prime` | [`structuralGraphOf_represents`](../../Dinitz1976/Structural/Main.lean#L129) | `gs-tcuts`, `plant-cuts`, `plant-min-weight`, `min-proper`, `plant-equiv`, `cycle`, `internal-both`, `attributed`, `two-bundles`, `shared-cut`, `tree`, [`crossing`](../../Dinitz1976/Quadrangle.lean#L130), `internal-tcut` | none |
| The contracted edges lie on no cycle (p. 301) | `contract-acyclic` | [`contractedEdges_not_isCyclicEdge`](../../Dinitz1976/Structural/Main.lean#L245) | `gs-tcuts`, `plant-cuts`, `plant-min-weight`, `min-proper`, `plant-equiv`, `cycle`, `internal-both`, `two-bundles`, `shared-cut` | none |
| Contracting edges on no cycle keeps a plant (p. 301) | `contract-plant` | [`isPlant_contract`](../../Dinitz1976/Contraction.lean#L388) | `plant-equiv`, `plant-cuts-two` | none |
| The structural graph Γ is a plant (p. 301) | `gamma` | [`gammaOf_isPlant`](../../Dinitz1976/Structural/Main.lean#L253) | `contract-acyclic`, `contract-plant`, `gamma-prime` | none |
| The centres of the labeled stars are fictitious (p. 301) | `fictitious` | [`psi_preimage_eq_empty`](../../Dinitz1976/Structural/Gamma.lean#L363) | `attributed`, `cycle` | none |
| The map φ' (p. 302) | `phi-prime` | [`phiPrime_injective_and_range_eq_compl_newVertices`](../../Dinitz1976/Structural/Gamma.lean#L390) | `attributed`, `fictitious` | none |
| The edges of Γ on no cycle are edges of Δ (p. 302) | `gamma-acyclic-edges` | [`gammaOf_acyclic_edges`](../../Dinitz1976/Structural/Main.lean#L262) | `gs-tcuts`, `plant-cuts`, `plant-min-weight`, `min-proper`, `plant-equiv`, `cycle`, `internal-both`, `two-bundles`, `shared-cut` | none |
| p-cuts of a plant (p. 303) | `plant-pcuts` | [`IsPlant.isPCut_iff`](../../Dinitz1976/PlantPCuts.lean#L255) | `plant-cuts`, `plant-min`, `plant-tcut` | none |
| Two non-adjacent edges of a cycle give a t-cut (p. 303) | `plant-tcut` | [`IsPlant.isTCut_of_not_adj`](../../Dinitz1976/PlantPCuts.lean#L190) | `plant-min`, `plant-cuts-two` | none |
| Proof of the main result (p. 303) | `main-proof` | [`gammaOf_represents`](../../Dinitz1976/Structural/Main.lean#L312) | `fictitious`, `attributed`, `gs-tcuts`, `plant-cuts`, `plant-min-weight`, `min-proper`, `plant-equiv`, `cycle`, `internal-both`, [`crossing`](../../Dinitz1976/Quadrangle.lean#L130), `two-bundles`, `shared-cut`, `tree`, `internal-tcut` | none |
| φ* on the p-cuts and the t-cuts (p. 303) | `phi-pt` | [`gammaOf_pCuts_tCuts`](../../Dinitz1976/Structural/PCuts.lean#L25) | `fictitious`, `attributed`, `plant-cuts-one`, `plant-cuts-two`, `plant-cuts`, `plant-min`, `gamma`, `main-proof` | none |
| The theorem for a graph from the theorem for plants (pp. 303, 304) | `circumference-reduction` | [`circumference_of_plants`](../../Dinitz1976/Circumference/Reduction.lean#L51) | `main` | none |
| A plant has no part homeomorphic to K5 or K3,3 (p. 304) | `no-kuratowski` | [`IsPlant.isEmpty_subdivision`](../../Dinitz1976/Circumference/Planar.lean#L36) | none | none |
| A plant is planar (p. 304) | `planar` | [`IsPlant.nonempty_planeDrawing`](../../Dinitz1976/Circumference/Planar.lean#L52) | `plant-equiv`, `no-kuratowski` | [`External.Kuratowski1930.nonempty_planeDrawing`](../../Dinitz1976/External/Kuratowski1930/Planar.lean#L31) |
| Footnote 4 (p. 304) | `fn4` | [`IsPlant.nonempty_planeDrawing_of_construction`](../../Dinitz1976/Circumference/Planar.lean#L60) | `plant-equiv` | none |
| The part inside a cycle is attached at one vertex (p. 304) | `regular-attach` | [`IsPlant.eq_of_adj_of_inside`](../../Dinitz1976/Circumference/Attach.lean#L216) | none | none |
| A plant has a regular plane representation (pp. 304, 305) | `regular` | [`IsPlant.exists_isRegular`](../../Dinitz1976/Circumference/Regular.lean#L387) | `planar`, `plant-equiv`, `regular-attach` | [`External.Kuratowski1930.nonempty_planeDrawing`](../../Dinitz1976/External/Kuratowski1930/Planar.lean#L31) |
| The thickened drawing and its boundary polygon (p. 305) | `thick` | [`IsPlant.thick`](../../Dinitz1976/Circumference/Thick.lean#L165) | `plant-equiv` | none |
| A proper cut parts the region and its boundary polygon (p. 305) | `cut-parts` | [`IsPlant.cut_parts`](../../Dinitz1976/Circumference/CutParts.lean#L400) | `plant-cuts`, `plant-equiv` | none |
| Circumference disposition for a plant (pp. 305, 306) | `pick` | [`IsPlant.circumference`](../../Dinitz1976/Circumference/Pick.lean#L41) | `plant-equiv`, `regular`, `thick`, `cut-parts` | [`External.Kuratowski1930.nonempty_planeDrawing`](../../Dinitz1976/External/Kuratowski1930/Planar.lean#L31) |

The route check ([`scripts/route_check.py`](../../scripts/route_check.py)) compares the formal proofs with
[`paper_routes.tsv`](paper_routes.tsv), the results that each of the paper's proofs uses. The differences are in
[`route_differences.tsv`](route_differences.tsv), each with its reason: most are uses that the paper leaves
implicit, or steps of the departures of Section 7.

## 9. Not formalized

- The algorithm for the structural graph, "трудоемкость которого (в машинных действиях) имеет порядок `np`" (p. 292):
  an announcement without a precise statement ("в настоящей работе алгоритм не рассматривается"). Karzanov and Timofeev
  published an algorithm in 1986 (Section 10).
- The remarks that the structural graph is a good model and that its formation is simple (p. 291), and that `G_S` is
  "отчасти сходен со звездой" (partly like the star) of `x_S` in the tree `Δ` (p. 299).

## 10. The paper in the literature

The search was made on 23 December 2026: web searches, Crossref, arXiv, and the reference lists of the papers on
minimum cuts below. The works kept are those that prove the paper's results again, extend them, or build
the structural graph, which is known today as the cactus representation of the minimum cuts.

### Before the paper

- R. E. Bixby, "The minimum number of edges and vertices in a graph with edge connectivity n and m n-bonds",
  Networks 5 (1975), 253–298, <https://doi.org/10.1002/net.1975.5.3.253> (received September 1973; announced in
  <https://doi.org/10.1090/S0002-9904-1974-13557-3>), works with multigraphs without weights. Its Lemma 1 (pp. 258–259)
  is the lemma on a quadrangle: two crossing minimum cuts part the vertices into four connected sets, consecutive
  ones joined by `λ/2` edges and opposite ones by none. Its Lemma 2 (pp. 261–263) refines the partition of one family of
  crossing minimum cuts into a cyclic one, to find a minimum cut that no other crosses; it states no structure of all the
  minimum cuts. Its Theorem E(c) (p. 297) is the bound `C(r, 2)` on the number of minimum cuts of a graph with `r`
  vertices and even edge connectivity. It cites no Russian work.
- M. V. Lomonosov and V. P. Polesskii, "Lower bound of network reliability", Problemy Peredachi Informatsii 8:2
  (1972), 47–53, in English Problems of Information Transmission 8 (1972), 118–123, <https://www.mathnet.ru/eng/ppi824>,
  prove, in Remark 2 (formula (13), pp. 50–51), that a graph with `n` vertices has at most `n(n − 1)/2` minimum cuts, as
  a corollary of a lower bound on the probability that a network stays connected, and state without proof that only
  the cycles with equal bundles of parallel edges attain it. Their graphs have no weights. Cong and Xu (2026, below)
  cite the bound to an earlier article of the same authors, Problemy Peredachi Informatsii 7:4 (1971), 78–81,
  <https://www.mathnet.ru/eng/ppi1665>, in which it was not found.

The paper adds the structural graph, which represents all the minimum cuts at once, arbitrary positive weights, and
the disposition on a circumference, from which it derives the bound. It cites neither work.

### Concurrent work

None was found.

### Since the paper

New proofs and generalizations:

- Ye. Dinitz and Z. Nutov, "Cactus tree type models for families of bisections of a set", undated manuscript,
  <https://www.openu.ac.il/home/nutov/newmod.pdf>. Their Theorem 3.1 says that a family of partitions of a set
  into two parts is represented by a cactus tree if and only if, for two crossing partitions, the four corners
  give partitions of the family and the partition into the two unions of opposite corners is not in it. This is
  the corrected footnote 3 with its converse (E6). They also describe the families that satisfy the first
  condition alone, with complete graphs in place of some cycles, and characterize the families that have a
  disposition on a circumference. The manuscript says that Theorem 3.1 was published as Theorem 4.2 of their paper "A 2-level
  cactus model for the system of minimum and minimum+1 edge-cuts in a graph and its incremental maintenance",
  STOC 1995, 509–518, <https://doi.org/10.1145/225058.225268>, that Fleiner and Jordán announced a similar
  characterization half a year later, and that it can also be deduced from W. H. Cunningham and J. Edmonds, "A
  combinatorial decomposition theory", Canadian Journal of Mathematics 32 (1980), 734–765,
  <https://doi.org/10.4153/CJM-1980-057-7>, and W. H. Cunningham, "Decomposition of submodular functions",
  Combinatorica 3 (1983), 53–68, <https://doi.org/10.1007/BF02579341>.
- T. Fleiner and T. Jordán, "Coverings and structure of crossing families", Mathematical Programming 84 (1999),
  505–518, <https://doi.org/10.1007/s101070050035> (received September 1995), prove that a symmetric family of sets that
  contains the intersection and the union of any two of its members that cross is exactly a family represented by a
  hypercactus, a tree-like arrangement of cycles and hyperedges with `O(n)` vertices (Theorem 3). The minimizers of a
  symmetric submodular function form such a family, and every such family arises in this way (Claim 5). For the minimum
  cuts of a connected graph the hypercactus has no hyperedges and is the cactus of the paper (Theorem 5 and the remark
  after it). They note that Cunningham and Edmonds' decomposition theory implies the representation, and that Dinitz
  and Nutov announced a similar result. S. Fujishige, "Canonical decompositions of symmetric submodular systems", Discrete Applied Mathematics 5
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
  Mathematics 65 (1996), 387–407, <https://doi.org/10.1016/0166-218X(95)00043-Q>, determine the largest number of minimum
  cuts of a `k`-edge-connected multigraph with `n` vertices: `C(n, 2)` for even `k`, the `n`-cycle with `k/2` parallel
  edges being the only graph that attains it for `n ≥ 3` (their Proposition 3.5, the case of footnote 1 for multigraphs
  with even `k`), and `⌊3n/2⌋ − 2` for odd `k ≥ 3` (Theorem 3.4), with the extremal graphs; and bounds for simple
  graphs. They credit the bound `C(n, 2)` and the cycle to the paper.
- D. R. Karger, "Global min-cuts in RNC, and other ramifications of a simple min-cut algorithm", SODA 1993, 21–30
  (Theorem 6.1), and D. R. Karger and C. Stein, "A new approach to the minimum cut problem", Journal of the ACM 43
  (1996), 601–640, <https://doi.org/10.1145/234533.234534>, prove the bound `n(n − 1)/2` again: the contraction
  algorithm finds each minimum cut with probability at least `2/(n(n − 1))`.
- H. Nagamochi, K. Nishimura and T. Ibaraki, "Computing all small cuts in undirected networks", ISAAC 1994, LNCS 834,
  190–198, and "Computing all small cuts in an undirected network", SIAM Journal on Discrete Mathematics 10 (1997),
  469–481, <https://doi.org/10.1137/S0895480194271323>, prove that a weighted graph has at most `C(n, 2)` cuts of weight
  less than `4/3` times the least weight, and that `4/3` cannot be raised (`K₄` has seven cuts below `(4/3 + ε)λ`).
- M. Henzinger and D. P. Williamson, "On the number of small cuts in a graph", Information Processing Letters 59
  (1996), 41–44, <https://doi.org/10.1016/0020-0190(96)00079-8>, prove that there are `O(n²)` cuts of weight less than
  `3/2` times the least weight, and note that three paths between two vertices have `(n/3)³` cuts of weight exactly
  `3/2` times it.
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

The plane topology of the proof of the theorem on circumference disposition is in the package
[PlaneGraphs](https://github.com/vltanh/lean4-plane-graphs), on the Jordan curve theorem and the theorem on theta curves of
[ContinuumTheory](https://github.com/vltanh/lean4-continuum-theory). Related Lean developments, none of them used:
straight-line planar drawings in `ℂ`, cactus graphs and the outerplanarity of cacti in
[google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers); polygonal plane drawings, faces and Euler's
formula in [formal-phylogenetics/lean4-nanuq](https://github.com/formal-phylogenetics/lean4-nanuq); Kuratowski's theorem for
planarity by rotation systems in [jtraverso/kuratowski](https://github.com/jtraverso/kuratowski) and
[Maokami/kuratowski-lean](https://github.com/Maokami/kuratowski-lean). The package's README lists them with the formalizations
of planarity and of the Jordan curve theorem in other systems.

## 11. What's next

### Open directions

- **Few queries for symmetric submodular functions.** The minimizers of a symmetric submodular function satisfy the
  first condition of the corrected footnote 3, by submodularity and posimodularity, but not always the second: the
  function that is `1` on the nonempty proper subsets of a set of four elements and `0` on the others is symmetric
  and submodular, and its minimizers give all seven partitions, which no plant represents (E6). Their
  representation needs complete graphs in place of some cycles (the semicrossing families of Dinitz and Nutov), or
  hyperedges (Fleiner and Jordán). He, Huang and Saranurak ask whether it can be constructed with few values of the
  function. C. Xu, "All minimum cuts of symmetric submodular functions", preprint, 2026,
  <https://arxiv.org/abs/2611.08253>, computes the canonical decomposition of Cunningham, which represents all the
  minimizers, with `O(n³)` values, as many as Queyranne's algorithm uses for one minimizer. For one minimizer a
  randomized algorithm uses about `n²` values (S. Mukhopadhyay and D. Nanongkai, <https://arxiv.org/abs/2103.15724>);
  whether as few suffice for all of them was not found answered. A formal statement would need a model of computation
  by queries.

### Simpler proofs

- **The theorem on circumference disposition without plane topology.** The boundary `M` of the thickened drawing is, read
  combinatorially, a closed walk around the plant that passes each edge on no cycle twice and each cycle once, and a proper
  cut crosses it twice. The order of the first visits to the vertices then places them on a circle as the theorem asks. This
  replaces the planarity of a plant, the regular drawing, the thickening and the theorem on theta curves by a walk and a
  parity count. It is proved in Lean as a theorem of its own, [`circumference_of_traversal`](../../Dinitz1976/Circumference.lean#L86), outside the chain of the paper's
  proofs.

- **The main result from footnote 3.** By the lemma on a quadrangle, the minimum cuts satisfy the assertion of the
  theorem on crossing minimum cuts, and the partition into the unions of opposite corners has the weight `2c`, so it is
  not a minimum cut. The corrected footnote then gives the main result at once. The weights are used in the
  lemma alone, and the graph `G_S`, its least weight and the weights in the factor-graphs are not needed. Dinitz and Nutov
  derive the main result in this way. It is proved in Lean as a theorem of its own, [`main_result_of_exists_plant`](../../Dinitz1976/Systems.lean#L696), on which
  the proof of [`main_result`](../../Dinitz1976/Structural/Main.lean#L495) does not rely.
- **Simpler proofs in the literature**: that of Fleiner and Frank for the main result, and that of Karger and Stein for the bound on the
  number of minimum cuts (from Karger 1993), which does not use the structural graph (Section 10).

### The formalization

- The package PlaneGraphs holds the plane topology the paper's Section 7 needs: straight-line drawings, the Jordan curve
  theorem for their cycles, regular drawings of cactus graphs inside a wedge, the outer face walk, the contour at distance
  `ε` and its cross-cuts. The identification of the region bounded by the contour with the closed `ε`-neighbourhood of the
  drawing with the insides of the cycles (Section 6) is not proved; it would need a nearest-point analysis at the edges,
  vertices and gaps.

- The corrected footnote 3 covers the families of Dinitz and Nutov's Theorem 3.1 (i). Their part (ii), the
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
