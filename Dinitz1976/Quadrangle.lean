module

public import Dinitz1976.Cuts
public import Dinitz1976.Parallel.System

/-! # Section 3: the lemma on a quadrangle, and the classes of the minimum cuts -/

@[expose] public section

namespace Dinitz1976

universe u v

variable {V : Type u} {E : Type v} {G : WeightedGraph V E}

/-- **Lemma on a quadrangle** (`quadrangle`), p. 4. Two transversal minimum cuts
`(A₁ ∪ A₂, A₃ ∪ A₄)` and `(A₁ ∪ A₄, A₂ ∪ A₃)` part the vertices into four nonempty sets. The opposite
ones are joined by no weight, the consecutive ones by `ĉ / 2`, and each is a side of a minimum cut. -/
theorem quadrangle [Finite E] (hw : G.Positive) {A₁ A₂ A₃ A₄ : Set V}
    (h₁ : A₁.Nonempty) (h₂ : A₂.Nonempty) (h₃ : A₃.Nonempty) (h₄ : A₄.Nonempty)
    (hdisj : List.Pairwise Disjoint [A₁, A₂, A₃, A₄]) (hunion : A₁ ∪ A₂ ∪ A₃ ∪ A₄ = Set.univ)
    (hR' : G.IsMinCut (A₁ ∪ A₂)) (hR'' : G.IsMinCut (A₁ ∪ A₄)) :
    (G.between A₁ A₃ = 0 ∧ G.between A₂ A₄ = 0 ∧
      G.between A₁ A₂ = G.minWeight / 2 ∧ G.between A₂ A₃ = G.minWeight / 2 ∧
      G.between A₃ A₄ = G.minWeight / 2 ∧ G.between A₄ A₁ = G.minWeight / 2) ∧
    (G.IsMinCut A₁ ∧ G.IsMinCut A₂ ∧ G.IsMinCut A₃ ∧ G.IsMinCut A₄) := by
  sorry

/-- **Theorem on crossing minimum cuts** (`crossing`), p. 4. -/
theorem crossing [Finite E] (hw : G.Positive) {X Y : Set V} (hX : G.IsMinCut X) (hY : G.IsMinCut Y)
    (h₁ : (X ∩ Y).Nonempty) (h₂ : (Xᶜ ∩ Yᶜ).Nonempty) : G.IsMinCut (X ∩ Y) := by
  sorry

/-- An `L`-class of a collection `L` of cuts, given by their sides: a maximal set of vertices separated
by none of the cuts. -/
def IsCutClass (L : Set (Set V)) (C : Set V) : Prop :=
  C.Nonempty ∧ Maximal (fun C : Set V => ∀ X ∈ L, C ⊆ X ∨ C ⊆ Xᶜ) C

/-- **The `L`-classes partition the vertices** (`classes-partition`), p. 4. -/
theorem isPartition_cutClass (L : Set (Set V)) : Setoid.IsPartition {C | IsCutClass L C} := by
  sorry

/-- The sides of the p-cuts of a graph. -/
def pSystem (G : WeightedGraph V E) : Set (Set V) := {X | G.IsPCut X}

/-- **The p-cuts and the minimum cuts have the same classes** (`classes`), p. 4. -/
theorem isCutClass_pCut_iff [Finite V] [Finite E] (hw : G.Positive) (C : Set V) :
    IsCutClass (pSystem G) C ↔ IsCutClass {X | G.IsMinCut X} C := by
  sorry

end Dinitz1976
