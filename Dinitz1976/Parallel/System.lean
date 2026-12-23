module

public import Dinitz1976.Defs

/-! # Section 2: finite systems of parallel cuts, and their bundles

The paper studies the p-cuts of a graph, and remarks (footnote 5) that only a finite system of parallel
partitions of a set matters. This file is about such a system `𝓛` on a set `V`, given by the sides of
its cuts: `X ∈ 𝓛` stands for the cut `(X, Xᶜ)` with its side `X` distinguished.

The paper's p-bundle `S(X) ∪ {R}`, for a cut `R = (X, Xᶜ)` and one of its sides `X`, is given by the
sides of its cuts that point away from it: `branches 𝓛 X` contains `Xᶜ` and, for each cut of
`S(X)`, the side contained in `X`. With the sides, a bundle that consists of one cut is determined by
the cut and the side `X`, as the paper requires. -/

@[expose] public section

namespace Dinitz1976

universe u

variable {V : Type u}

/-- A finite system of mutually parallel cuts of `V` with nonempty sides, given by the set of the sides
of its cuts. -/
structure IsParallelSystem (𝓛 : Set (Set V)) : Prop where
  finite : 𝓛.Finite
  compl_mem : ∀ X ∈ 𝓛, Xᶜ ∈ 𝓛
  nonempty : ∀ X ∈ 𝓛, X.Nonempty
  parallel : ∀ X ∈ 𝓛, ∀ Y ∈ 𝓛, ¬ Transversal X Y

/-- The cut `(Z, Zᶜ)` lies between the cuts `(X, Xᶜ)` and `(Y, Yᶜ)`, where `X` and `Y` are disjoint: it
separates `X` from `Y`. -/
def Separates (Z X Y : Set V) : Prop := (X ⊆ Z ∧ Y ⊆ Zᶜ) ∨ (X ⊆ Zᶜ ∧ Y ⊆ Z)

/-- The distinct cuts `(X, Xᶜ)` and `(Y, Yᶜ)` of `𝓛` are neighboring: no other cut of `𝓛` lies between
them, that is, separates a side of the first from a side of the second that is disjoint from it. -/
def Neighboring (𝓛 : Set (Set V)) (X Y : Set V) : Prop :=
  X ∈ 𝓛 ∧ Y ∈ 𝓛 ∧ Y ≠ X ∧ Y ≠ Xᶜ ∧
    ∀ X' ∈ ({X, Xᶜ} : Set (Set V)), ∀ Y' ∈ ({Y, Yᶜ} : Set (Set V)), Disjoint X' Y' →
      ∀ Z ∈ 𝓛, Separates Z X' Y' → Z = X ∨ Z = Xᶜ ∨ Z = Y ∨ Z = Yᶜ

/-- The bundle `S(X) ∪ {R}` of the cut `R = (X, Xᶜ)` and its side `X`, by the sides that point away from
it: `Xᶜ`, and the sides contained in `X` of the cuts that neighbor `R`. -/
def branches (𝓛 : Set (Set V)) (X : Set V) : Set (Set V) :=
  insert Xᶜ {Y | Y ⊂ X ∧ Neighboring 𝓛 X Y}

/-- A bundle of `𝓛`. When `𝓛` has no cut, there is one bundle, which is empty. -/
def IsBundle (𝓛 : Set (Set V)) (B : Set (Set V)) : Prop :=
  (∃ X ∈ 𝓛, B = branches 𝓛 X) ∨ (𝓛 = ∅ ∧ B = ∅)

/-- The vertex `v` is attributed to the bundle `B`: it is in none of the sides that point away from
`B`. -/
def Attributed (B : Set (Set V)) (v : V) : Prop := ∀ Y ∈ B, v ∉ Y

variable {𝓛 : Set (Set V)}

/-- **A cut of the system that separates `X` does not separate `Xᶜ`** (`not-both`), p. 3. -/
theorem IsParallelSystem.not_separate_both (h : IsParallelSystem 𝓛) {X Y : Set V} (hX : X ∈ 𝓛)
    (hY : Y ∈ 𝓛) (h₁ : (X ∩ Y).Nonempty) (h₂ : (X ∩ Yᶜ).Nonempty) :
    ¬ ((Xᶜ ∩ Y).Nonempty ∧ (Xᶜ ∩ Yᶜ).Nonempty) := by
  sorry

/-- **The cuts of a bundle are pairwise neighboring** (`neighboring`), p. 3. -/
theorem IsParallelSystem.neighboring_of_mem_branches (h : IsParallelSystem 𝓛) {X Y Z : Set V}
    (hX : X ∈ 𝓛) (hY : Y ∈ branches 𝓛 X) (hZ : Z ∈ branches 𝓛 X) (hYZ : Y ≠ Z) :
    Neighboring 𝓛 Y Z := by
  sorry

/-- **A bundle is determined by each of its cuts and the side that contains it** (`canonical`),
p. 3. -/
theorem IsParallelSystem.branches_eq_of_mem (h : IsParallelSystem 𝓛) {X Y : Set V} (hX : X ∈ 𝓛)
    (hY : Y ∈ branches 𝓛 X) : branches 𝓛 Yᶜ = branches 𝓛 X := by
  sorry

/-- **Pairwise neighboring cuts are in one bundle** (`maximal-in-bundle`), p. 3. -/
theorem IsParallelSystem.exists_bundle_of_pairwise (h : IsParallelSystem 𝓛)
    {𝓡 : Set (Sym2 (Set V))} (h𝓡 : ∀ R ∈ 𝓡, ∃ X ∈ 𝓛, R = s(X, Xᶜ))
    (hp : ∀ X Y : Set V, s(X, Xᶜ) ∈ 𝓡 → s(Y, Yᶜ) ∈ 𝓡 → s(X, Xᶜ) ≠ s(Y, Yᶜ) → Neighboring 𝓛 X Y) :
    ∃ B, IsBundle 𝓛 B ∧ 𝓡 ⊆ (fun Y => s(Y, Yᶜ)) '' B := by
  sorry

/-- **Every vertex is attributed to exactly one bundle** (`attributed`), p. 3. -/
theorem IsParallelSystem.existsUnique_attributed (h : IsParallelSystem 𝓛) (v : V) :
    ∃! B, IsBundle 𝓛 B ∧ Attributed B v := by
  sorry

/-- **Two distinct bundles share at most one cut** (`shared-cut`), p. 3. -/
theorem IsParallelSystem.shared_cut_unique (h : IsParallelSystem 𝓛) {B B' : Set (Set V)}
    (hB : IsBundle 𝓛 B) (hB' : IsBundle 𝓛 B') (hne : B ≠ B') {X Y : Set V}
    (hX : (X ∈ B ∨ Xᶜ ∈ B) ∧ (X ∈ B' ∨ Xᶜ ∈ B')) (hY : (Y ∈ B ∨ Yᶜ ∈ B) ∧ (Y ∈ B' ∨ Yᶜ ∈ B')) :
    s(X, Xᶜ) = s(Y, Yᶜ) := by
  sorry

/-- **Every cut belongs to two bundles, on its two sides** (`two-bundles`), p. 3. -/
theorem IsParallelSystem.bundles_of_cut (h : IsParallelSystem 𝓛) {X : Set V} (hX : X ∈ 𝓛) :
    branches 𝓛 X ≠ branches 𝓛 Xᶜ ∧
      ∀ B, IsBundle 𝓛 B ∧ (X ∈ B ∨ Xᶜ ∈ B) ↔ B = branches 𝓛 X ∨ B = branches 𝓛 Xᶜ := by
  sorry

/-- The cuts of `𝓛` that separate `v₁` from `v₂`, each by its side that contains `v₁`. -/
def chain (𝓛 : Set (Set V)) (v₁ v₂ : V) : Set (Set V) := {X ∈ 𝓛 | v₁ ∈ X ∧ v₂ ∉ X}

/-- **The cuts that separate two vertices form a chain** (`chain`), p. 3. -/
theorem IsParallelSystem.chain_total (h : IsParallelSystem 𝓛) {v₁ v₂ : V} {X Y : Set V}
    (hX : X ∈ chain 𝓛 v₁ v₂) (hY : Y ∈ chain 𝓛 v₁ v₂) : X ⊆ Y ∨ Y ⊆ X := by
  sorry

/-- **Consecutive cuts of the chain belong to one bundle** (`chain-consecutive`), p. 3:
`S(X_i) ∪ {R_i} = S(X̄_{i-1}) ∪ {R_{i-1}}`. -/
theorem IsParallelSystem.chain_consecutive (h : IsParallelSystem 𝓛) {v₁ v₂ : V} {X Y : Set V}
    (hX : X ∈ chain 𝓛 v₁ v₂) (hY : Y ∈ chain 𝓛 v₁ v₂) (hXY : X ⊂ Y)
    (hcons : ∀ Z ∈ chain 𝓛 v₁ v₂, X ⊆ Z → Z ⊆ Y → Z = X ∨ Z = Y) :
    Neighboring 𝓛 X Y ∧ branches 𝓛 Y = branches 𝓛 Xᶜ := by
  sorry

/-- **The ends of the chain** (`chain-ends`), p. 3: `v₁` is attributed to the bundle of the least set of
the chain, and `v₂` to that of the complement of the greatest. -/
theorem IsParallelSystem.chain_ends (h : IsParallelSystem 𝓛) {v₁ v₂ : V} {X Y : Set V}
    (hX : X ∈ chain 𝓛 v₁ v₂) (hXmin : ∀ Z ∈ chain 𝓛 v₁ v₂, X ⊆ Z)
    (hY : Y ∈ chain 𝓛 v₁ v₂) (hYmax : ∀ Z ∈ chain 𝓛 v₁ v₂, Z ⊆ Y) :
    Attributed (branches 𝓛 X) v₁ ∧ Attributed (branches 𝓛 Yᶜ) v₂ := by
  sorry

end Dinitz1976
