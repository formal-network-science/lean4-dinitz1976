module

public import Dinitz1976.Cycle.Shrink

/-! # Section 4: the theorem on cycle -/

@[expose] public section

namespace Dinitz1976

universe u v

variable {V : Type u} {E : Type v}

/-- The graph `H` is a `c`-cycle: its vertices can be placed on a cycle so that the edges between two
consecutive vertices have the total weight `c / 2`, and no weight joins two other vertices. -/
def IsCCycle (H : WeightedGraph V E) (c : ℝ) : Prop :=
  ∃ (m : ℕ) (x : Fin m ≃ V), 3 ≤ m ∧ ∀ i j, i ≠ j →
    ((SimpleGraph.cycleGraph m).Adj i j → H.between {x i} {x j} = c / 2) ∧
    (¬ (SimpleGraph.cycleGraph m).Adj i j → H.between {x i} {x j} = 0)

variable [Finite V] [Finite E] {G : WeightedGraph V E}

/-- **Theorem on cycle** (`cycle`), p. 5. When a bundle has an internal t-cut, the graph `G_S` is a
`ĉ`-cycle on the vertices `x_R` of the cuts of the bundle. -/
theorem cycle_theorem (hG : G.Connected) (hw : G.Positive) {B : Set (Set V)}
    (hB : IsBundle (pSystem G) B) {Z : Set V} (hZ : G.IsInternal B Z) :
    IsCCycle (shrunkGraph G B) G.minWeight ∧ ∀ x : ShrunkVertex B, x.1 ∈ B := by
  sorry

/-- **Remark on the t-cuts of `G_S`** (`cycle-remark`), p. 6. They are the cuts that separate the cycle
`G_S` into two connected parts with at least two vertices each. -/
theorem cycle_remark (hG : G.Connected) (hw : G.Positive) {B : Set (Set V)}
    (hB : IsBundle (pSystem G) B) {Z : Set V} (hZ : G.IsInternal B Z) (P : Set (ShrunkVertex B)) :
    (shrunkGraph G B).IsTCut P ↔
      (shrunkGraph G B).IsProperCut P ∧ 2 ≤ P.ncard ∧ 2 ≤ Pᶜ.ncard := by
  sorry

end Dinitz1976
