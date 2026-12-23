module

public import Dinitz1976.Cuts

/-! # Section 1: plants and their proper cuts -/

@[expose] public section

namespace Dinitz1976

universe u v

variable {W : Type u} {Γ : SimpleGraph W}

/-- Property II: an edge belongs to at most one simple cycle. -/
def EdgeInOneCycle (Γ : SimpleGraph W) : Prop :=
  ∀ ⦃u v : W⦄ (C : Γ.Walk u u) (D : Γ.Walk v v), C.IsCycle → D.IsCycle →
    ∀ e ∈ C.edges, e ∈ D.edges → C.toSubgraph = D.toSubgraph

/-- **Properties I and II are equivalent** (`plant-equiv`), p. 1. -/
theorem isPlant_iff_edgeInOneCycle : IsPlant Γ ↔ Γ.Connected ∧ EdgeInOneCycle Γ := by
  sorry

/-- The edges of the cut `(X, Xᶜ)` of a simple graph. -/
def cutEdgeSet (Γ : SimpleGraph W) (X : Set W) : Set (Sym2 W) :=
  {e ∈ Γ.edgeSet | ∃ x ∈ X, ∃ y ∈ Xᶜ, e = s(x, y)}

/-- **The proper cuts of a plant** (`plant-cuts`), p. 1. They are the one-edge cuts, whose edge is not
cyclic, and the two-edge cuts, whose two edges are in one simple cycle. -/
theorem IsPlant.isProperCut_iff [Finite W] (hΓ : IsPlant Γ) (c : ℝ) (X : Set W) :
    (cPlant Γ c).IsProperCut X ↔
      (∃ e, ¬ IsCyclicEdge Γ e ∧ cutEdgeSet Γ X = {e}) ∨
      (∃ (e f : Sym2 W) (u : W) (C : Γ.Walk u u), e ≠ f ∧ C.IsCycle ∧ e ∈ C.edges ∧ f ∈ C.edges ∧
        cutEdgeSet Γ X = {e, f}) := by
  sorry

/-- **Each non-cyclic edge of a plant is the edge of one proper cut** (`plant-cuts-one`), p. 1. -/
theorem IsPlant.existsUnique_cut_one [Finite W] (hΓ : IsPlant Γ) (c : ℝ) {e : Sym2 W}
    (he : e ∈ Γ.edgeSet) (hc : ¬ IsCyclicEdge Γ e) :
    ∃! R, R ∈ (cPlant Γ c).properCuts ∧ ∃ X, R = s(X, Xᶜ) ∧ cutEdgeSet Γ X = {e} := by
  sorry

/-- **Each pair of edges of a simple cycle of a plant is the set of edges of one proper cut**
(`plant-cuts-two`), p. 1. -/
theorem IsPlant.existsUnique_cut_two [Finite W] (hΓ : IsPlant Γ) (c : ℝ) {u : W} {C : Γ.Walk u u}
    (hC : C.IsCycle) {e f : Sym2 W} (he : e ∈ C.edges) (hf : f ∈ C.edges) (hef : e ≠ f) :
    ∃! R, R ∈ (cPlant Γ c).properCuts ∧ ∃ X, R = s(X, Xᶜ) ∧ cutEdgeSet Γ X = {e, f} := by
  sorry

/-- **The minimum cuts of a `c`-plant** (`plant-min`), p. 1: they are its proper cuts. -/
theorem IsPlant.minCuts_eq [Finite W] (hΓ : IsPlant Γ) {c : ℝ} (hc : 0 < c) :
    (cPlant Γ c).minCuts = (cPlant Γ c).properCuts := by
  sorry

/-- Every minimum cut of a `c`-plant has the weight `c`. -/
theorem IsPlant.cutWeight_eq [Finite W] (hΓ : IsPlant Γ) {c : ℝ} (hc : 0 < c) {X : Set W}
    (hX : (cPlant Γ c).IsMinCut X) : (cPlant Γ c).cutWeight X = c := by
  sorry

/-- **The least weight of a cut of a `c`-plant is `c`** (`plant-min-weight`), p. 1. -/
theorem IsPlant.minWeight_eq [Finite W] [Nontrivial W] (hΓ : IsPlant Γ) {c : ℝ} (hc : 0 < c) :
    (cPlant Γ c).minWeight = c := by
  sorry

end Dinitz1976
