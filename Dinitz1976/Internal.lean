module

public import Dinitz1976.Quadrangle

/-! # Section 3: the bundle for which a t-cut is internal -/

@[expose] public section

namespace Dinitz1976

universe u v

variable {V : Type u} {E : Type v}

/-- The cuts of `𝓛` that neighbor the cut `(Z, Zᶜ)` in the system `𝓛 ∪ {(Z, Zᶜ)}`, each by its side
contained in `Z` or in `Zᶜ`. -/
def neighborsOf (𝓛 : Set (Set V)) (Z : Set V) : Set (Set V) :=
  {Y | (Y ⊆ Z ∨ Y ⊆ Zᶜ) ∧ Y ∈ 𝓛 ∧ Neighboring (𝓛 ∪ {Z, Zᶜ}) Z Y}

/-- **The cuts that neighbor a further parallel cut form a bundle, the only one whose cuts it
separates** (`internal`), p. 4. The cut `(Z, Zᶜ)` is not in the system `𝓛` and is parallel to its
cuts. -/
theorem IsParallelSystem.internal {𝓛 : Set (Set V)} (h : IsParallelSystem 𝓛) {Z : Set V}
    (hZ : Z.Nonempty) (hZc : Zᶜ.Nonempty) (hmem : Z ∉ 𝓛) (hpar : ∀ X ∈ 𝓛, ¬ Transversal Z X) :
    IsBundle 𝓛 (neighborsOf 𝓛 Z) ∧
      ∀ B, IsBundle 𝓛 B → B ≠ neighborsOf 𝓛 Z → ∀ Y ∈ B, ∀ Y' ∈ B, ¬ Separates Z Y Y' := by
  sorry

/-- `(Z, Zᶜ)` is a t-cut: a minimum cut transversal to some minimum cut. -/
def WeightedGraph.IsTCut (G : WeightedGraph V E) (Z : Set V) : Prop :=
  G.IsMinCut Z ∧ ∃ Y, G.IsMinCut Y ∧ Transversal Z Y

/-- The t-cut `(Z, Zᶜ)` is internal for the bundle `B` of p-cuts: `B` consists of the p-cuts that
neighbor it. -/
def WeightedGraph.IsInternal (G : WeightedGraph V E) (B : Set (Set V)) (Z : Set V) : Prop :=
  G.IsTCut Z ∧ B = neighborsOf (pSystem G) Z

/-- **Every t-cut is internal for one bundle of p-cuts** (`internal-tcut`), p. 4. -/
theorem existsUnique_isInternal [Finite V] (G : WeightedGraph V E) {Z : Set V} (hZ : G.IsTCut Z) :
    ∃! B, IsBundle (pSystem G) B ∧ G.IsInternal B Z := by
  sorry

end Dinitz1976
