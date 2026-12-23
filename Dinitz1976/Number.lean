module

public import Dinitz1976.Circumference

/-! # The theorem on the number of minimum cuts -/

@[expose] public section

namespace Dinitz1976

universe u v

variable {V : Type u} {E : Type v} [Finite V] [Finite E]

/-- **Theorem on the number of minimum cuts** (`number`), p. 2: the bound. -/
theorem number_le (G : WeightedGraph V E) (hG : G.Connected) (hw : G.Positive) :
    G.minCuts.ncard ≤ Nat.card V * (Nat.card V - 1) / 2 := by
  sorry

/-- **Theorem on the number of minimum cuts** (`number-attained`), p. 2: the cycle whose edges have equal
weights attains the bound. -/
theorem number_weightedCycle {n : ℕ} (hn : 0 < n) {w : ℝ} (hw : 0 < w) :
    (weightedCycle n w).minCuts.ncard = n * (n - 1) / 2 := by
  sorry

/-- **The graphs that attain the bound** (`fn3`), footnote 3: they are the graphs that become a cycle
whose edges have the same weight when parallel edges are merged. -/
theorem number_eq_iff (G : WeightedGraph V E) (hG : G.Connected) (hw : G.Positive) :
    G.minCuts.ncard = Nat.card V * (Nat.card V - 1) / 2 ↔
      ∃ (x : ZMod (Nat.card V) ≃ V) (w : ℝ), 0 < w ∧ ∀ i j, i ≠ j →
        ((j = i + 1 ∨ i = j + 1) → G.between {x i} {x j} = w) ∧
        (¬ (j = i + 1 ∨ i = j + 1) → G.between {x i} {x j} = 0) := by
  sorry

end Dinitz1976
