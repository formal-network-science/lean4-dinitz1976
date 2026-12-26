module

public import Dinitz1976.EmptyBundle
public import Dinitz1976.Structural.Inserted
public import Dinitz1976.Systems

/-! # The minimum cuts of a graph and its structural graph: the proofs of the statements of record

Restates each theorem of `Dinitz1976.Challenge` word for word, in the namespace `Dinitz1976Challenge`,
and proves it from the library. It is the entry point of the library. -/

@[expose] public section

namespace Dinitz1976Challenge

open Dinitz1976

universe u v

variable {V : Type u} {E : Type v} [Finite V] [Finite E]

/-- **Main result** (p. 291). For a connected graph `G` with positive edge weights there are a
`ĉ`-plant `Γ` and a map `φ` from the vertices of `G` to those of `Γ` such that

* (a) `φ v₁ = φ v₂` exactly when no minimum cut of `G` separates `v₁` and `v₂`;
* (b) `φ*` maps the set of proper cuts of `Γ` onto the set of minimum cuts of `G`. -/
theorem main_result (G : WeightedGraph V E) (hG : G.Connected) (hw : G.Positive) :
    ∃ (W : Type u) (_ : Finite W) (Γ : SimpleGraph W) (φ : V → W), IsPlant Γ ∧
      (∀ v₁ v₂, φ v₁ = φ v₂ ↔ ∀ X, G.IsMinCut X → (v₁ ∈ X ↔ v₂ ∈ X)) ∧
      pullCut φ '' (cPlant Γ G.minWeight).properCuts = G.minCuts := by
  exact Dinitz1976.main_result G hG hw

/-- **The cuts of a `c`-plant** (p. 291). Its proper cuts are its minimum cuts, and they have the
weight `c`. -/
theorem cPlant_cuts {W : Type u} [Finite W] {Γ : SimpleGraph W} (hΓ : IsPlant Γ) {c : ℝ}
    (hc : 0 < c) :
    (cPlant Γ c).minCuts = (cPlant Γ c).properCuts ∧
      ∀ X, (cPlant Γ c).IsMinCut X → (cPlant Γ c).cutWeight X = c := by
  exact ⟨hΓ.minCuts_eq hc, fun X hX => hΓ.cutWeight_eq hc hX⟩

/-- **Theorem on circumference disposition** (p. 292). The vertices of `G` can be placed at distinct
points of a circle so that the sides of each minimum cut are the sets of the vertices on the two open
arcs between two points of the circle. -/
theorem circumference (G : WeightedGraph V E) (hG : G.Connected) (hw : G.Positive) :
    ∃ p : V → AddCircle (1 : ℝ), Function.Injective p ∧ ∀ X, G.IsMinCut X →
      ∃ a b, a ≠ b ∧ p ⁻¹' Set.cIoo a b = X ∧ p ⁻¹' Set.cIoo b a = Xᶜ := by
  exact Dinitz1976.circumference G hG hw

/-- **Theorem on the number of minimum cuts** (p. 292), the bound. -/
theorem number_le (G : WeightedGraph V E) (hG : G.Connected) (hw : G.Positive) :
    G.minCuts.ncard ≤ Nat.card V * (Nat.card V - 1) / 2 := by
  exact Dinitz1976.number_le G hG hw

/-- **Theorem on the number of minimum cuts** (p. 292), the equality. The cycle with `n` vertices whose
edges have equal weights attains the bound. -/
theorem number_weightedCycle {n : ℕ} (hn : 0 < n) {w : ℝ} (hw : 0 < w) :
    (weightedCycle n w).minCuts.ncard = n * (n - 1) / 2 := by
  exact Dinitz1976.number_weightedCycle hn hw

/-- **The graphs that attain the bound** (footnote 1, p. 292). They are the graphs that become a cycle whose
edges have the same weight `w` when loops are ignored and parallel edges are merged into one edge, whose
weight is the sum of theirs: the vertices are numbered by `ZMod n` so that the edges between two distinct
vertices have the total weight `w` when the vertices are consecutive, and there is none otherwise. A single
vertex, and two vertices joined by edges, count as cycles. -/
theorem number_eq_iff (G : WeightedGraph V E) (hG : G.Connected) (hw : G.Positive) :
    G.minCuts.ncard = Nat.card V * (Nat.card V - 1) / 2 ↔
      ∃ (x : ZMod (Nat.card V) ≃ V) (w : ℝ), 0 < w ∧ ∀ i j, i ≠ j →
        ((j = i + 1 ∨ i = j + 1) → G.between {x i} {x j} = w) ∧
        (¬ (j = i + 1 ∨ i = j + 1) → G.between {x i} {x j} = 0) := by
  exact Dinitz1976.number_eq_iff G hG hw

set_option linter.unusedVariables false in
set_option linter.unusedSectionVars false in
/-- **Proposition on the structure of the system of p-cuts** (p. 293). There are a tree `Δ`, all of whose
edges have the weight `ĉ`, and a map `ψ` from the vertices of `G` to those of `Δ` such that

* (a) `ψ v₁ = ψ v₂` exactly when no p-cut separates `v₁` and `v₂`;
* (b) `ψ*` is a one-to-one correspondence between the proper cuts of `Δ` and the p-cuts of `G`. -/
theorem pcuts_structure (G : WeightedGraph V E) (hG : G.Connected) (hw : G.Positive) :
    ∃ (W : Type u) (_ : Finite W) (Δ : SimpleGraph W) (ψ : V → W), Δ.IsTree ∧
      (∀ e, (cPlant Δ G.minWeight).weight e = G.minWeight) ∧
      (∀ v₁ v₂, ψ v₁ = ψ v₂ ↔ ∀ X, G.IsPCut X → (v₁ ∈ X ↔ v₂ ∈ X)) ∧
      Set.BijOn (pullCut ψ) (cPlant Δ G.minWeight).properCuts G.pCuts := by
  exact Dinitz1976.pcuts_structure G hG

omit [Finite V] in
/-- **Lemma on a quadrangle** (pp. 296-297). Let `(A₁ ∪ A₂, A₃ ∪ A₄)` and `(A₁ ∪ A₄, A₂ ∪ A₃)` be transversal
minimum cuts. Then (a) no weight joins `A₁` and `A₃`, nor `A₂` and `A₄`, and the weight `ĉ / 2` joins
each other pair; and (b) each of the four sets is a side of a minimum cut. -/
theorem quadrangle (G : WeightedGraph V E) (hw : G.Positive) {A₁ A₂ A₃ A₄ : Set V}
    (h₁ : A₁.Nonempty) (h₂ : A₂.Nonempty) (h₃ : A₃.Nonempty) (h₄ : A₄.Nonempty)
    (hdisj : List.Pairwise Disjoint [A₁, A₂, A₃, A₄]) (hunion : A₁ ∪ A₂ ∪ A₃ ∪ A₄ = Set.univ)
    (hR' : G.IsMinCut (A₁ ∪ A₂)) (hR'' : G.IsMinCut (A₁ ∪ A₄)) :
    (G.between A₁ A₃ = 0 ∧ G.between A₂ A₄ = 0 ∧
      G.between A₁ A₂ = G.minWeight / 2 ∧ G.between A₂ A₃ = G.minWeight / 2 ∧
      G.between A₃ A₄ = G.minWeight / 2 ∧ G.between A₄ A₁ = G.minWeight / 2) ∧
    (G.IsMinCut A₁ ∧ G.IsMinCut A₂ ∧ G.IsMinCut A₃ ∧ G.IsMinCut A₄) := by
  exact Dinitz1976.quadrangle hw h₁ h₂ h₃ h₄ hdisj hunion hR' hR''

omit [Finite V] in
/-- **Theorem on crossing minimum cuts** (p. 297), in its closest correct form. -/
theorem crossing (G : WeightedGraph V E) (hw : G.Positive) {X Y : Set V} (hX : G.IsMinCut X)
    (hY : G.IsMinCut Y) (h₁ : (X ∩ Y).Nonempty) (h₂ : (Xᶜ ∩ Yᶜ).Nonempty) : G.IsMinCut (X ∩ Y) := by
  exact Dinitz1976.crossing hw hX hY h₁ h₂

/-- **Proposition on the classes of the p-cuts** (p. 298). Two vertices that no p-cut separates are separated
by no minimum cut: the classes into which the p-cuts part the vertices are those of all the minimum
cuts. -/
theorem classes (G : WeightedGraph V E) (hw : G.Positive) (v₁ v₂ : V) :
    (∀ X, G.IsPCut X → (v₁ ∈ X ↔ v₂ ∈ X)) ↔ ∀ X, G.IsMinCut X → (v₁ ∈ X ↔ v₂ ∈ X) := by
  exact forall_isPCut_iff hw v₁ v₂

end Dinitz1976Challenge
