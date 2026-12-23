module

public import Dinitz1976.Number

/-! # Footnote 6: systems of partitions with the crossing property -/

@[expose] public section

namespace Dinitz1976

universe u

variable {V : Type u} [Finite V]

/-- A system of partitions of `V` into two nonempty sets, given by the sides of its partitions, that has
the property of the theorem on crossing minimum cuts. -/
structure IsCrossingSystem (𝓕 : Set (Set V)) : Prop where
  compl_mem : ∀ X ∈ 𝓕, Xᶜ ∈ 𝓕
  nonempty : ∀ X ∈ 𝓕, X.Nonempty
  inter_mem : ∀ X ∈ 𝓕, ∀ Y ∈ 𝓕, (X ∩ Y).Nonempty → (Xᶜ ∩ Yᶜ).Nonempty → X ∩ Y ∈ 𝓕

/-- A plant `Γ` and a map `φ` to its vertices represent the system `𝓕`, as in (a) and (b) of the main
result. -/
def Represents {W : Type u} (Γ : SimpleGraph W) (φ : V → W) (𝓕 : Set (Set V)) : Prop :=
  IsPlant Γ ∧ (∀ v₁ v₂, φ v₁ = φ v₂ ↔ ∀ X ∈ 𝓕, v₁ ∈ X ↔ v₂ ∈ X) ∧
    pullCut φ '' (cPlant Γ 1).properCuts = {R | ∃ X ∈ 𝓕, R = s(X, Xᶜ)}

/-- **The structural graph of a system of partitions** (`fn6`), footnote 6, in corrected form. A system
with the crossing property in which, for transversal partitions `(X, Xᶜ)` and `(Y, Yᶜ)`, the opposite
parts never form a partition of the system, is represented by a plant. -/
theorem IsCrossingSystem.exists_plant {𝓕 : Set (Set V)} (h : IsCrossingSystem 𝓕)
    (hdiag : ∀ X ∈ 𝓕, ∀ Y ∈ 𝓕, Transversal X Y → (X ∩ Y) ∪ (Xᶜ ∩ Yᶜ) ∉ 𝓕) :
    ∃ (W : Type u) (_ : Finite W) (Γ : SimpleGraph W) (φ : V → W), Represents Γ φ 𝓕 := by
  sorry

/-- **Footnote 6 is false as printed** (`fn6-false`): all the partitions of a set of four elements into
two nonempty sets form a system with the crossing property that no plant represents. -/
theorem fn6_false :
    IsCrossingSystem {X : Set (Fin 4) | X.Nonempty ∧ Xᶜ.Nonempty} ∧
      ¬ ∃ (W : Type) (_ : Finite W) (Γ : SimpleGraph W) (φ : Fin 4 → W),
        Represents Γ φ {X : Set (Fin 4) | X.Nonempty ∧ Xᶜ.Nonempty} := by
  sorry

end Dinitz1976
