module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Topology.Instances.AddCircle.Defs

/-! # The definitions of the Challenge

The definitions that the Challenge states its theorems with, between the markers of
`scripts/sync_challenge_defs.py`, which copies them word for word into the Challenge,
`palomar/Dinitz1976/Challenge.lean`.

This module imports exactly what the Challenge imports: Lean and Mathlib. -/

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
