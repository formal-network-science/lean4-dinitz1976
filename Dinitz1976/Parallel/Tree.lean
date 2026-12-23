module

public import Dinitz1976.Parallel.System
public import Dinitz1976.Plants

/-! # Section 2: the structural tree of a system of parallel cuts

The vertices of the tree are the bundles, and its edges join the bundles that share a cut. -/

@[expose] public section

namespace Dinitz1976

universe u

variable {V : Type u} {𝓛 : Set (Set V)}

/-- The bundles of `𝓛`, the vertices of its structural tree. -/
def Bundle (𝓛 : Set (Set V)) : Type u := {B : Set (Set V) // IsBundle 𝓛 B}

/-- The structural tree `Δ` of `𝓛`: two bundles are joined when they share a cut, on its two sides. -/
def structuralTree (𝓛 : Set (Set V)) : SimpleGraph (Bundle 𝓛) :=
  SimpleGraph.fromRel fun B B' => ∃ X ∈ B.1, Xᶜ ∈ B'.1

/-- The map `ψ`: the bundle to which a vertex is attributed. -/
noncomputable def IsParallelSystem.psi (h : IsParallelSystem 𝓛) (v : V) : Bundle 𝓛 :=
  ⟨(h.existsUnique_attributed v).choose, (h.existsUnique_attributed v).choose_spec.1.1⟩

/-- The structural graph of a system of parallel cuts is a tree (`tree`), p. 3. -/
theorem IsParallelSystem.structuralTree_isTree (h : IsParallelSystem 𝓛) :
    (structuralTree 𝓛).IsTree := by
  sorry

/-- **The structure of a finite system of parallel partitions of a set** (`fn5`), footnote 5. There is a
finite tree `Δ` and a map `ψ` from the set to its vertices such that two elements have the same image
when no partition of the system separates them, and `ψ*` is a one-to-one correspondence between the
proper cuts of `Δ` and the partitions of the system. -/
theorem IsParallelSystem.exists_tree (h : IsParallelSystem 𝓛) (c : ℝ) :
    ∃ (W : Type u) (_ : Finite W) (Δ : SimpleGraph W) (ψ : V → W), Δ.IsTree ∧
      (∀ v₁ v₂, ψ v₁ = ψ v₂ ↔ ∀ X ∈ 𝓛, v₁ ∈ X ↔ v₂ ∈ X) ∧
      Set.BijOn (pullCut ψ) (cPlant Δ c).properCuts {R | ∃ X ∈ 𝓛, R = s(X, Xᶜ)} := by
  sorry

/-- **The proper cuts of a tree** (`pcuts-tree-cuts`), p. 3: when all the edges have the weight `c`, the
proper cuts, the minimum cuts, the p-cuts and the one-edge cuts are the same. -/
theorem tree_cuts {W : Type u} [Finite W] {Δ : SimpleGraph W} (hΔ : Δ.IsTree) {c : ℝ} (hc : 0 < c) :
    (cPlant Δ c).properCuts = (cPlant Δ c).minCuts ∧ (cPlant Δ c).minCuts = (cPlant Δ c).pCuts ∧
      (∀ X, (cPlant Δ c).IsProperCut X ↔ ∃ e, cutEdgeSet Δ X = {e}) ∧ ∀ e, (cPlant Δ c).weight e = c := by
  sorry

end Dinitz1976
