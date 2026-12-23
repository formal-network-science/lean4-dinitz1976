module

public import Dinitz1976.Structural.Graph

/-! # The main result -/

@[expose] public section

namespace Dinitz1976

universe u v

variable {V : Type u} {E : Type v} [Finite V] [Finite E]

/-- **Main result** (`main`), p. 2. -/
theorem main_result (G : WeightedGraph V E) (hG : G.Connected) (hw : G.Positive) :
    ∃ (W : Type u) (_ : Finite W) (Γ : SimpleGraph W) (φ : V → W), IsPlant Γ ∧
      (∀ v₁ v₂, φ v₁ = φ v₂ ↔ ∀ X, G.IsMinCut X → (v₁ ∈ X ↔ v₂ ∈ X)) ∧
      pullCut φ '' (cPlant Γ G.minWeight).properCuts = G.minCuts := by
  sorry

/-- **The correspondence `φ*` is almost one-to-one** (`almost`), p. 2. The plant and the map can be chosen
so that each t-cut is the image of one proper cut, and each p-cut that of at most three: the bridge
of the p-cut, and the two edges at each of its ends that is on a cycle. -/
theorem main_result_almost_injective (G : WeightedGraph V E) (hG : G.Connected) (hw : G.Positive) :
    ∃ (W : Type u) (_ : Finite W) (Γ : SimpleGraph W) (φ : V → W), IsPlant Γ ∧
      (∀ v₁ v₂, φ v₁ = φ v₂ ↔ ∀ X, G.IsMinCut X → (v₁ ∈ X ↔ v₂ ∈ X)) ∧
      pullCut φ '' (cPlant Γ G.minWeight).properCuts = G.minCuts ∧
      (∀ X, G.IsTCut X → {R ∈ (cPlant Γ G.minWeight).properCuts | pullCut φ R = s(X, Xᶜ)}.ncard = 1) ∧
      (∀ X, G.IsPCut X → {R ∈ (cPlant Γ G.minWeight).properCuts | pullCut φ R = s(X, Xᶜ)}.ncard ≤ 3) := by
  sorry

end Dinitz1976
