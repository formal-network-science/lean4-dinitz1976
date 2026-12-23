module

public import Dinitz1976.Defs
public import Mathlib.Data.EReal.Basic

/-! # Section 1: cuts and minimum cuts

The weight `c(A, B)` of the edges between two sets of vertices and its rules, the connected graphs by
their cuts, the existence of minimum cuts, and the claim of p. 1 that a minimum cut is proper.

The paper gives the infinite weight to a cut with an empty side. `extCutWeight` is this weight, and
`isMinCut_iff_extCutWeight` says that, on two vertices or more, the minimum cuts for it are the
minimum cuts of `WeightedGraph.IsMinCut`. -/

@[expose] public section

namespace Dinitz1976

universe u v

variable {V : Type u} {E : Type v}

namespace WeightedGraph

variable (G : WeightedGraph V E)

open Classical in
/-- The weight of a cut with the paper's convention: infinite when a side is empty. -/
noncomputable def extCutWeight (X : Set V) : EReal :=
  if X = ∅ ∨ Xᶜ = ∅ then ⊤ else (G.cutWeight X : EReal)

/-- **The convention on empty sides** (`min-convention`). On two vertices or more, the minimum cuts
are the cuts whose weight is least when a cut with an empty side has infinite weight. -/
theorem isMinCut_iff_extCutWeight [Nontrivial V] (X : Set V) :
    G.IsMinCut X ↔ ∀ Y, G.extCutWeight X ≤ G.extCutWeight Y := by
  sorry

variable {G}

/-- The weight of a minimum cut is `ĉ(G)`. -/
theorem IsMinCut.cutWeight_eq {X : Set V} (hX : G.IsMinCut X) : G.cutWeight X = G.minWeight := by
  sorry

/-- **A minimum cut is proper** (`min-proper`), p. 1. -/
theorem IsMinCut.isProperCut [Finite V] [Finite E] (hG : G.Connected) (hw : G.Positive) {X : Set V}
    (hX : G.IsMinCut X) : G.IsProperCut X := by
  sorry

end WeightedGraph

end Dinitz1976
