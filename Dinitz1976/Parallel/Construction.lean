module

public import Dinitz1976.Parallel.Tree
public import Dinitz1976.Quadrangle

/-! # Section 2: the structural tree of the p-cuts of a graph

The construction of the paper merges the vertices attributed to each bundle, adds a vertex for each
bundle to which no vertex is attributed, and replaces an edge `{v₁, v₂}` of the graph by the edges
`{x_{S_i}, x_{S_{i+1}}}` along the bundles between `v₁` and `v₂`. Here `S_i` is the bundle of the `i`-th
cut `(X_i, X_iᶜ)` that separates `v₁` from `v₂` and its side `X_i`, and `S_{i+1}` that of the cut and
its side `X_iᶜ` (`IsParallelSystem.chain_consecutive`). -/

@[expose] public section

namespace Dinitz1976

universe u v

variable {V : Type u} {E : Type v} (G : WeightedGraph V E)

/-- The edges of `G` whose sequence of edges contains `{x_B, x_B'}`: the edges `{v₁, v₂}` for which a
p-cut `(X, Xᶜ)` separates `v₁ ∈ X` from `v₂`, `B` is the bundle of this cut on the side `X`, and `B'` its
bundle on the side `Xᶜ`. -/
def routedEdges (B B' : Bundle (pSystem G)) : Set E :=
  {e | ∃ v₁ v₂, G.ends e = s(v₁, v₂) ∧ ∃ X ∈ chain (pSystem G) v₁ v₂,
    B.1 = branches (pSystem G) X ∧ B'.1 = branches (pSystem G) Xᶜ}

/-- The graph `Δ` that the paper constructs from `G`: two bundles are joined when the sequence of some
edge of `G` contains the edge that joins them. -/
def constructedTree : SimpleGraph (Bundle (pSystem G)) :=
  SimpleGraph.fromRel fun B B' => (routedEdges G B B').Nonempty

/-- The p-cuts of a graph are a finite system of parallel cuts. -/
theorem isParallelSystem_pSystem [Finite V] : IsParallelSystem (pSystem G) := by
  sorry

variable {G}

/-- **Proposition, (a)** (`pcuts-construction-a`), p. 3. The graph that the paper constructs is a tree,
and the weights of the edges of `G` merged into each of its edges add up to `ĉ`. -/
theorem constructedTree_isTree [Finite V] [Finite E] (hG : G.Connected) (hw : G.Positive) :
    (constructedTree G).IsTree ∧ ∀ B B', (constructedTree G).Adj B B' →
      ∑ᶠ e ∈ routedEdges G B B', G.weight e = G.minWeight := by
  sorry

/-- **Proposition, (b)** (`pcuts-construction-b`), p. 3. The vertices of the constructed graph are the
bundles, and its edges are the pairs of bundles that share a p-cut: each p-cut gives one edge, and each
edge comes from one p-cut. -/
theorem constructedTree_edges [Finite V] [Finite E] (hG : G.Connected) (hw : G.Positive) :
    constructedTree G = structuralTree (pSystem G) ∧
      ∀ B B', (constructedTree G).Adj B B' ↔
        ∃! X, G.IsPCut X ∧ B.1 = branches (pSystem G) X ∧ B'.1 = branches (pSystem G) Xᶜ := by
  sorry

/-- **Proposition on the structure of the system of p-cuts** (`pcuts`), p. 2. -/
theorem pcuts_structure [Finite V] [Finite E] (G : WeightedGraph V E) (hG : G.Connected)
    (hw : G.Positive) :
    ∃ (W : Type u) (_ : Finite W) (Δ : SimpleGraph W) (ψ : V → W), Δ.IsTree ∧
      (∀ e, (cPlant Δ G.minWeight).weight e = G.minWeight) ∧
      (∀ v₁ v₂, ψ v₁ = ψ v₂ ↔ ∀ X, G.IsPCut X → (v₁ ∈ X ↔ v₂ ∈ X)) ∧
      Set.BijOn (pullCut ψ) (cPlant Δ G.minWeight).properCuts G.pCuts := by
  sorry

end Dinitz1976
