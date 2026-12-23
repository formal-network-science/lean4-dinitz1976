module

public import Dinitz1976.Structural.Main

/-! # The theorem on circumference disposition -/

@[expose] public section

namespace Dinitz1976

universe u v

variable {V : Type u} {E : Type v} [Finite V] [Finite E]

/-- **Theorem on circumference disposition** (`circumference`), p. 2. The vertices can be placed at
distinct points of a circle so that the two sides of each minimum cut are the vertices on the two open
arcs between two points of the circle. -/
theorem circumference (G : WeightedGraph V E) (hG : G.Connected) (hw : G.Positive) :
    ∃ p : V → AddCircle (1 : ℝ), Function.Injective p ∧ ∀ X, G.IsMinCut X →
      ∃ a b, a ≠ b ∧ p ⁻¹' Set.cIoo a b = X ∧ p ⁻¹' Set.cIoo b a = Xᶜ := by
  sorry

end Dinitz1976
