module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Topology.Instances.AddCircle.Defs

/-! # The minimum cuts of a graph and its structural graph: the statements of record

E. A. Dinitz, A. V. Karzanov and M. V. Lomonosov, *On the structure of the system of minimum edge cuts of
a graph* (in Russian), in A. A. Fridman (ed.), *Issledovaniya po Diskretnoi Optimizatsii*, Nauka,
Moscow, 1976, pp. 290–306, whose pages are cited here. A. V. Karzanov's English translation, which ends
in Section 5, is at <https://alexander-karzanov.net/ScannedOld/76_cactus_transl.pdf>.

A graph has finitely many vertices and edges, is connected, and has a positive real weight on each edge;
parallel edges and loops are allowed. A *cut* is a partition of the vertices into two sets. Its weight is
the sum of the weights of the edges between the sets, and the least weight of a cut with nonempty sides is
`ĉ`; the cuts of this weight are the *minimum cuts*. A cut is *proper* when the removal of its edges
leaves exactly two connected components. Here a cut is given by one side `X`, the other being `Xᶜ`; where
cuts are counted or mapped, a cut is the unordered pair `s(X, Xᶜ)`.

A *plant* is a connected graph in which two distinct simple cycles share at most one vertex: every edge is
in at most one simple cycle. It is a `c`-plant when its edges on no cycle have the weight `c` and those on
a cycle `c / 2`. The main result represents all the minimum cuts of a graph by the proper cuts of a plant,
known as the cactus representation of the minimum cuts. The theorem on the disposition of the vertices
on a circle follows from it, and the bound on the number of minimum cuts is a corollary of that theorem.

Two cuts are *transversal* when they part the vertices into four nonempty sets, and *parallel*
otherwise. A *p-cut* is a minimum cut that is parallel to every minimum cut.

The theorem on crossing minimum cuts is printed with the one condition that `X ∩ Y` is nonempty, and
concludes that `(X ∪ Y, Xᶜ ∪ Yᶜ)` is a minimum cut, a pair of sets that is a partition only when `X = Y`.
`crossing` is its closest correct form: it adds the condition that `Xᶜ ∩ Yᶜ` is nonempty, without which
the theorem is false, and concludes that `X ∩ Y` is a side of a minimum cut, as the proof of the
proposition on the classes applies it.

The library also has the other claims of the paper, among them the theorem on cycle (p. 299) and the
constructions of the tree and of the structural graph, which need the bundles of p-cuts, and footnotes 2 and 3
on systems of partitions of a set. Footnote 3 is about the systems for which the theorem on crossing minimum
cuts is true. With the theorem in its corrected form it is false, and it is proved there with one more
condition on the system. -/

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace Dinitz1976

universe u v

/-- A graph with a real weight on each edge. The vertices are the elements of `V` and the edges those
of `E`; `ends e` is the unordered pair of the end vertices of `e`. Several edges may join the same
two vertices, and an edge may be a loop, which belongs to no cut. -/
structure WeightedGraph (V : Type u) (E : Type v) where
  /-- The two end vertices of an edge. -/
  ends : E → Sym2 V
  /-- The weight `c(e)` of an edge. -/
  weight : E → ℝ

namespace WeightedGraph

variable {V : Type u} {E : Type v} (G : WeightedGraph V E)

/-- Every edge has a positive weight. -/
def Positive : Prop := ∀ e, 0 < G.weight e

/-- The simple graph on the vertices of `G` that joins two distinct vertices when an edge of `G` in
`F` joins them. -/
def graphOn (F : Set E) : SimpleGraph V := SimpleGraph.fromEdgeSet (G.ends '' F)

/-- The graph `G` is connected. -/
def Connected : Prop := (G.graphOn Set.univ).Connected

/-- The edges of `G` that join a vertex of `A` and a vertex of `B`. -/
def edgesBetween (A B : Set V) : Set E := {e | ∃ x ∈ A, ∃ y ∈ B, G.ends e = s(x, y)}

/-- `c(A, B)`: the sum of the weights of the edges that join a vertex of `A` and a vertex of `B`. -/
noncomputable def between (A B : Set V) : ℝ := ∑ᶠ e ∈ G.edgesBetween A B, G.weight e

/-- The edges of the cut `(X, Xᶜ)`. -/
def cutEdges (X : Set V) : Set E := G.edgesBetween X Xᶜ

/-- The weight of the cut `(X, Xᶜ)`. -/
noncomputable def cutWeight (X : Set V) : ℝ := G.between X Xᶜ

/-- `(X, Xᶜ)` is a minimum cut (an m-cut): both of its sides are nonempty, and no cut with nonempty
sides has a smaller weight. -/
def IsMinCut (X : Set V) : Prop :=
  X.Nonempty ∧ Xᶜ.Nonempty ∧
    ∀ Y : Set V, Y.Nonempty → Yᶜ.Nonempty → G.cutWeight X ≤ G.cutWeight Y

/-- The least weight `ĉ(G)` of a cut with nonempty sides. -/
noncomputable def minWeight : ℝ :=
  sInf {w | ∃ X : Set V, X.Nonempty ∧ Xᶜ.Nonempty ∧ G.cutWeight X = w}

/-- `(X, Xᶜ)` is a proper cut: the removal of its edges leaves exactly two connected components. -/
def IsProperCut (X : Set V) : Prop :=
  Nat.card (G.graphOn (G.cutEdges X)ᶜ).ConnectedComponent = 2

/-- The set `M(G)` of the minimum cuts, each an unordered pair `{X, Xᶜ}` of complementary sets. -/
def minCuts : Set (Sym2 (Set V)) := {R | ∃ X, G.IsMinCut X ∧ R = s(X, Xᶜ)}

/-- The set `P(G)` of the proper cuts, each an unordered pair `{X, Xᶜ}` of complementary sets. -/
def properCuts : Set (Sym2 (Set V)) := {R | ∃ X, G.IsProperCut X ∧ R = s(X, Xᶜ)}

end WeightedGraph

/-- The cuts `(X, Xᶜ)` and `(Y, Yᶜ)` are transversal: they part the vertices into four nonempty sets.
Cuts that are not transversal are parallel. -/
def Transversal {V : Type u} (X Y : Set V) : Prop :=
  (X ∩ Y).Nonempty ∧ (X ∩ Yᶜ).Nonempty ∧ (Xᶜ ∩ Y).Nonempty ∧ (Xᶜ ∩ Yᶜ).Nonempty

/-- `(X, Xᶜ)` is a p-cut: a minimum cut parallel to every minimum cut. -/
def WeightedGraph.IsPCut {V : Type u} {E : Type v} (G : WeightedGraph V E) (X : Set V) : Prop :=
  G.IsMinCut X ∧ ∀ Y, G.IsMinCut Y → ¬ Transversal X Y

/-- The set `M_p(G)` of the p-cuts, each an unordered pair `{X, Xᶜ}` of complementary sets. -/
def WeightedGraph.pCuts {V : Type u} {E : Type v} (G : WeightedGraph V E) : Set (Sym2 (Set V)) :=
  {R | ∃ X, G.IsPCut X ∧ R = s(X, Xᶜ)}

/-- `φ*`: the cut `(φ⁻¹ X, φ⁻¹ Xᶜ)` that a map `φ` of the vertices makes of a cut `(X, Xᶜ)`. -/
def pullCut {V : Type u} {W : Type u} (φ : V → W) : Sym2 (Set W) → Sym2 (Set V) :=
  Sym2.map (φ ⁻¹' ·)

/-- A plant: a connected graph in which any two distinct simple cycles have at most one vertex in
common. The graph is simple, so that each cycle has three vertices or more. -/
def IsPlant {W : Type u} (Γ : SimpleGraph W) : Prop :=
  Γ.Connected ∧ ∀ ⦃u v : W⦄ (C : Γ.Walk u u) (D : Γ.Walk v v), C.IsCycle → D.IsCycle →
    C.toSubgraph ≠ D.toSubgraph → (C.toSubgraph.verts ∩ D.toSubgraph.verts).Subsingleton

/-- An edge is cyclic when a simple cycle contains it. -/
def IsCyclicEdge {W : Type u} (Γ : SimpleGraph W) (e : Sym2 W) : Prop :=
  ∃ (u : W) (C : Γ.Walk u u), C.IsCycle ∧ e ∈ C.edges

open Classical in
/-- The graph `Γ` with weight `c` on each non-cyclic edge and `c / 2` on each cyclic edge: when `Γ` is
a plant, the `c`-plant on `Γ`. -/
noncomputable def cPlant {W : Type u} (Γ : SimpleGraph W) (c : ℝ) : WeightedGraph W Γ.edgeSet where
  ends e := e
  weight e := if IsCyclicEdge Γ e then c / 2 else c

/-- The cycle with the `n` vertices and the `n` edges `ZMod n`, the edge `i` joining `i` and `i + 1`,
in which every edge has the weight `w`. For `n = 2` it has two parallel edges. -/
def weightedCycle (n : ℕ) (w : ℝ) : WeightedGraph (ZMod n) (ZMod n) where
  ends i := s(i, i + 1)
  weight _ := w

end Dinitz1976
-- END SHARED DEFINITIONS

namespace Dinitz1976Challenge

open Dinitz1976

universe u v

variable {V : Type u} {E : Type v} [Finite V] [Finite E]

/-- **Main result** (p. 291). For a connected graph `G` with positive edge weights there are a
`ĉ`-plant `Γ` and a map `φ` from the vertices of `G` to those of `Γ` such that

* (a) `φ v₁ = φ v₂` exactly when no minimum cut of `G` separates `v₁` and `v₂`;
* (b) `φ*` maps the set of proper cuts of `Γ` onto the set of minimum cuts of `G`. -/
theorem main_result (G : WeightedGraph V E) (hG : G.Connected) (hw : G.Positive) :
    ∃ (W : Type u) (_ : Finite W) (Γ : SimpleGraph W) (φ : V → W), IsPlant Γ ∧
      (∀ v₁ v₂, φ v₁ = φ v₂ ↔ ∀ X, G.IsMinCut X → (v₁ ∈ X ↔ v₂ ∈ X)) ∧
      pullCut φ '' (cPlant Γ G.minWeight).properCuts = G.minCuts := by
  sorry

/-- **The cuts of a `c`-plant** (p. 291). Its proper cuts are its minimum cuts, and they have the
weight `c`. -/
theorem cPlant_cuts {W : Type u} [Finite W] {Γ : SimpleGraph W} (hΓ : IsPlant Γ) {c : ℝ}
    (hc : 0 < c) :
    (cPlant Γ c).minCuts = (cPlant Γ c).properCuts ∧
      ∀ X, (cPlant Γ c).IsMinCut X → (cPlant Γ c).cutWeight X = c := by
  sorry

/-- **Theorem on circumference disposition** (p. 292). The vertices of `G` can be placed at distinct
points of a circle so that the sides of each minimum cut are the sets of the vertices on the two open
arcs between two points of the circle. -/
theorem circumference (G : WeightedGraph V E) (hG : G.Connected) (hw : G.Positive) :
    ∃ p : V → AddCircle (1 : ℝ), Function.Injective p ∧ ∀ X, G.IsMinCut X →
      ∃ a b, a ≠ b ∧ p ⁻¹' Set.cIoo a b = X ∧ p ⁻¹' Set.cIoo b a = Xᶜ := by
  sorry

/-- **Theorem on the number of minimum cuts** (p. 292), the bound. -/
theorem number_le (G : WeightedGraph V E) (hG : G.Connected) (hw : G.Positive) :
    G.minCuts.ncard ≤ Nat.card V * (Nat.card V - 1) / 2 := by
  sorry

/-- **Theorem on the number of minimum cuts** (p. 292), the equality. The cycle with `n` vertices whose
edges have equal weights attains the bound. -/
theorem number_weightedCycle {n : ℕ} (hn : 0 < n) {w : ℝ} (hw : 0 < w) :
    (weightedCycle n w).minCuts.ncard = n * (n - 1) / 2 := by
  sorry

/-- **The graphs that attain the bound** (footnote 1, p. 292). They are the graphs that become a cycle whose
edges have the same weight `w` when loops are ignored and parallel edges are merged into one edge, whose
weight is the sum of theirs: the vertices are numbered by `ZMod n` so that the edges between two distinct
vertices have the total weight `w` when the vertices are consecutive, and there is none otherwise. A single
vertex, and two vertices joined by edges, count as cycles. -/
theorem number_eq_iff (G : WeightedGraph V E) (hG : G.Connected) (hw : G.Positive) :
    G.minCuts.ncard = Nat.card V * (Nat.card V - 1) / 2 ↔
      ∃ (x : ZMod (Nat.card V) ≃ V) (w : ℝ), 0 < w ∧ ∀ i j, i ≠ j →
        ((j = i + 1 ∨ i = j + 1) → G.between {x i} {x j} = w) ∧
        (¬ (j = i + 1 ∨ i = j + 1) → G.between {x i} {x j} = 0) := by
  sorry

/-- **Proposition on the structure of the system of p-cuts** (p. 293). There are a tree `Δ`, all of whose
edges have the weight `ĉ`, and a map `ψ` from the vertices of `G` to those of `Δ` such that

* (a) `ψ v₁ = ψ v₂` exactly when no p-cut separates `v₁` and `v₂`;
* (b) `ψ*` is a one-to-one correspondence between the proper cuts of `Δ` and the p-cuts of `G`. -/
theorem pcuts_structure (G : WeightedGraph V E) (hG : G.Connected) (hw : G.Positive) :
    ∃ (W : Type u) (_ : Finite W) (Δ : SimpleGraph W) (ψ : V → W), Δ.IsTree ∧
      (∀ e, (cPlant Δ G.minWeight).weight e = G.minWeight) ∧
      (∀ v₁ v₂, ψ v₁ = ψ v₂ ↔ ∀ X, G.IsPCut X → (v₁ ∈ X ↔ v₂ ∈ X)) ∧
      Set.BijOn (pullCut ψ) (cPlant Δ G.minWeight).properCuts G.pCuts := by
  sorry

omit [Finite V] in
/-- **Lemma on a quadrangle** (pp. 296-297). Let `(A₁ ∪ A₂, A₃ ∪ A₄)` and `(A₁ ∪ A₄, A₂ ∪ A₃)` be transversal
minimum cuts. Then (a) no weight joins `A₁` and `A₃`, nor `A₂` and `A₄`, and the weight `ĉ / 2` joins
each other pair; and (b) each of the four sets is a side of a minimum cut. -/
theorem quadrangle (G : WeightedGraph V E) (hw : G.Positive) {A₁ A₂ A₃ A₄ : Set V}
    (h₁ : A₁.Nonempty) (h₂ : A₂.Nonempty) (h₃ : A₃.Nonempty) (h₄ : A₄.Nonempty)
    (hdisj : List.Pairwise Disjoint [A₁, A₂, A₃, A₄]) (hunion : A₁ ∪ A₂ ∪ A₃ ∪ A₄ = Set.univ)
    (hR' : G.IsMinCut (A₁ ∪ A₂)) (hR'' : G.IsMinCut (A₁ ∪ A₄)) :
    (G.between A₁ A₃ = 0 ∧ G.between A₂ A₄ = 0 ∧
      G.between A₁ A₂ = G.minWeight / 2 ∧ G.between A₂ A₃ = G.minWeight / 2 ∧
      G.between A₃ A₄ = G.minWeight / 2 ∧ G.between A₄ A₁ = G.minWeight / 2) ∧
    (G.IsMinCut A₁ ∧ G.IsMinCut A₂ ∧ G.IsMinCut A₃ ∧ G.IsMinCut A₄) := by
  sorry

omit [Finite V] in
/-- **Theorem on crossing minimum cuts** (p. 297), in its closest correct form. -/
theorem crossing (G : WeightedGraph V E) (hw : G.Positive) {X Y : Set V} (hX : G.IsMinCut X)
    (hY : G.IsMinCut Y) (h₁ : (X ∩ Y).Nonempty) (h₂ : (Xᶜ ∩ Yᶜ).Nonempty) : G.IsMinCut (X ∩ Y) := by
  sorry

/-- **Proposition on the classes of the p-cuts** (p. 298). Two vertices that no p-cut separates are separated
by no minimum cut: the classes into which the p-cuts part the vertices are those of all the minimum
cuts. -/
theorem classes (G : WeightedGraph V E) (hw : G.Positive) (v₁ v₂ : V) :
    (∀ X, G.IsPCut X → (v₁ ∈ X ↔ v₂ ∈ X)) ↔ ∀ X, G.IsMinCut X → (v₁ ∈ X ↔ v₂ ∈ X) := by
  sorry

end Dinitz1976Challenge
