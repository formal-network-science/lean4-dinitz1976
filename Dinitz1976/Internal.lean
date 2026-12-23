module

public import Dinitz1976.Parallel.Construction

/-! # Section 3: the bundle for which a t-cut is internal -/

@[expose] public section

namespace Dinitz1976

universe u v

variable {V : Type u} {E : Type v}

/-- The cuts of `𝓛` that neighbor the cut `(Z, Zᶜ)` in the system `𝓛 ∪ {(Z, Zᶜ)}`, each by its side
contained in `Z` or in `Zᶜ`. -/
def neighborsOf (𝓛 : Set (Set V)) (Z : Set V) : Set (Set V) :=
  {Y | (Y ⊆ Z ∨ Y ⊆ Zᶜ) ∧ Y ∈ 𝓛 ∧ Neighboring (𝓛 ∪ {Z, Zᶜ}) Z Y}

/-- The orientation that a further cut `(Z, Zᶜ)` gives: the sides contained in `Z` or in `Zᶜ`. -/
def sidesWithin (𝓛 : Set (Set V)) (Z : Set V) : Set (Set V) := {Y ∈ 𝓛 | Y ⊆ Z ∨ Y ⊆ Zᶜ}

theorem sidesWithin_compl (𝓛 : Set (Set V)) (Z : Set V) :
    sidesWithin 𝓛 Zᶜ = sidesWithin 𝓛 Z := by
  ext Y
  simp only [sidesWithin, compl_compl, Set.mem_ofPred_eq, or_comm]

/-- The system with a further parallel cut. -/
theorem IsParallelSystem.insert_cut {𝓛 : Set (Set V)} (h : IsParallelSystem 𝓛) {Z : Set V}
    (hZ : Z.Nonempty) (hZc : Zᶜ.Nonempty) (hpar : ∀ X ∈ 𝓛, ¬ Transversal Z X) :
    IsParallelSystem (𝓛 ∪ {Z, Zᶜ}) := by
  have self : ∀ X : Set V, ¬ Transversal X X := fun X h => by simpa using h.2.1
  have hswap : ∀ {X Y : Set V}, ¬ Transversal X Y → ¬ Transversal X Yᶜ := fun h h' =>
    h (transversal_compl_right.1 h')
  have hswap' : ∀ {X Y : Set V}, ¬ Transversal X Y → ¬ Transversal Xᶜ Y := fun h h' =>
    h (transversal_compl_left.1 h')
  refine ⟨h.finite.union (Set.toFinite _), ?_, ?_, ?_⟩
  · rintro X (hX | rfl | rfl)
    · exact Or.inl (h.compl_mem X hX)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl (compl_compl Z))
  · rintro X (hX | rfl | rfl)
    · exact h.nonempty X hX
    · exact hZ
    · exact hZc
  · rintro X (hX | rfl | rfl) Y (hY | rfl | rfl)
    · exact h.parallel X hX Y hY
    · exact fun h => hpar X hX h.symm
    · exact hswap fun h => hpar X hX h.symm
    · exact hpar Y hY
    · exact self _
    · exact hswap (self _)
    · exact hswap' (hpar Y hY)
    · exact hswap' (self _)
    · exact hswap (hswap' (self _))

theorem IsParallelSystem.isOrientation_sidesWithin {𝓛 : Set (Set V)} (h : IsParallelSystem 𝓛)
    {Z : Set V} (hZ : Z.Nonempty) (hZc : Zᶜ.Nonempty) (hmem : Z ∉ 𝓛)
    (hpar : ∀ X ∈ 𝓛, ¬ Transversal Z X) : IsOrientation 𝓛 (sidesWithin 𝓛 Z) := by
  have h' := h.insert_cut hZ hZc hpar
  refine ⟨fun Y hY => hY.1, fun Y hY => ⟨?_, fun hYO => ⟨h.compl_mem Y hY, ?_⟩⟩,
    fun Y hY X hX hXY => ⟨hX, hY.2.imp hXY.trans hXY.trans⟩⟩
  · obtain ⟨z, hz⟩ := hZ
    obtain ⟨z', hz'⟩ := hZc
    have hne : Y ≠ Z := fun he => hmem (he ▸ hY)
    have hne' : Yᶜ ≠ Z := fun he => hmem (he ▸ h.compl_mem Y hY)
    rintro ⟨-, h₁ | h₁⟩ ⟨-, h₂ | h₂⟩
    · by_cases hzY : z' ∈ Y
      · exact hz' (h₂ hzY)
      · exact hz' (h₁ hzY)
    · exact hne' (h₁.antisymm (Set.subset_compl_comm.1 h₂))
    · exact hne (h₂.antisymm (Set.compl_subset_compl.1 h₁))
    · by_cases hzY : z ∈ Y
      · exact h₂ hzY hz
      · exact h₁ hzY hz
  · have h₁ : ¬ Y ⊆ Z := fun h => hYO ⟨hY, Or.inl h⟩
    have h₂ : ¬ Y ⊆ Zᶜ := fun h => hYO ⟨hY, Or.inr h⟩
    rcases h'.cases (Or.inl hY) (Or.inr (Or.inl rfl) : Z ∈ 𝓛 ∪ {Z, Zᶜ}) with h | h | h | h
    · exact absurd h h₁
    · exact Or.inr (Set.compl_subset_compl.2 h)
    · exact absurd (Set.subset_compl_iff_disjoint_right.2 h) h₂
    · exact Or.inl h

/-- The maximal sides of this orientation are the cuts that neighbor `(Z, Zᶜ)`. -/
theorem IsParallelSystem.tops_sidesWithin {𝓛 : Set (Set V)} (h : IsParallelSystem 𝓛)
    {Z : Set V} (hZ : Z.Nonempty) (hZc : Zᶜ.Nonempty) (hmem : Z ∉ 𝓛)
    (hpar : ∀ X ∈ 𝓛, ¬ Transversal Z X) : tops (sidesWithin 𝓛 Z) = neighborsOf 𝓛 Z := by
  have h' := h.insert_cut hZ hZc hpar
  have hZ' : Z ∈ 𝓛 ∪ {Z, Zᶜ} := Or.inr (Or.inl rfl)
  have hmemc : Zᶜ ∉ 𝓛 := fun hc => hmem (h.compl_mem_iff.1 hc)
  -- The claim for a side contained in one of the sides `W` of the further cut.
  have key : ∀ W : Set V, W ∈ 𝓛 ∪ {Z, Zᶜ} → W ∉ 𝓛 → (∀ Y, Y ∈ 𝓛 ∪ {Z, Zᶜ} → Y ∈ 𝓛 ∨ Y = W ∨ Y = Wᶜ) →
      sidesWithin 𝓛 W = sidesWithin 𝓛 Z → ∀ Y ∈ 𝓛, Y ⊆ W →
      (Maximal (· ∈ sidesWithin 𝓛 Z) Y ↔ Neighboring (𝓛 ∪ {Z, Zᶜ}) W Y) := by
    intro W hW hWmem hcases hO Y hY hYW
    have hne : Y ≠ W := fun he => hWmem (he ▸ hY)
    obtain ⟨y, hy⟩ := h.nonempty Y hY
    rw [← hO]
    constructor
    · intro hmax
      refine ((h'.neighboring_iff (Or.inl hY) hW (hYW.ssubset_of_ne hne)).2 ?_).symm
      intro U hU hYU hUW
      rcases hcases U hU with hU | rfl | rfl
      · exact Or.inl ((hmax.le_of_ge ⟨hU, Or.inl hUW⟩ hYU).antisymm hYU)
      · exact Or.inr rfl
      · exact absurd (hYW hy) (hYU hy)
    · intro hn
      refine ⟨⟨hY, Or.inl hYW⟩, ?_⟩
      rintro U ⟨hU, hUW | hUW⟩ hYU
      · rcases (h'.neighboring_iff (Or.inl hY) hW (hYW.ssubset_of_ne hne)).1 hn.symm U (Or.inl hU)
          hYU hUW with rfl | rfl
        · exact subset_rfl
        · exact absurd hU hWmem
      · exact absurd (hYW hy) (hUW (hYU hy))
  have key₁ := key Z hZ' hmem (fun Y hY => hY) rfl
  have key₂ := key Zᶜ (Or.inr (Or.inr rfl)) hmemc (fun Y hY => by
    rw [compl_compl]
    rcases hY with hY | rfl | rfl
    · exact Or.inl hY
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)) (sidesWithin_compl 𝓛 Z)
  ext Y
  constructor
  · intro hY
    obtain ⟨hY𝓛, hYZ | hYZ⟩ := hY.prop
    · exact ⟨Or.inl hYZ, hY𝓛, (key₁ Y hY𝓛 hYZ).1 hY⟩
    · exact ⟨Or.inr hYZ, hY𝓛, h'.neighboring_compl_left.1 ((key₂ Y hY𝓛 hYZ).1 hY)⟩
  · rintro ⟨hYZ | hYZ, hY𝓛, hn⟩
    · exact (key₁ Y hY𝓛 hYZ).2 hn
    · exact (key₂ Y hY𝓛 hYZ).2 (h'.neighboring_compl_left.2 hn)

/-- **The cuts that neighbor a further parallel cut form a bundle, and it separates no two cuts of any
other bundle** (`internal`), p. 296. The cut `(Z, Zᶜ)` is not in the system `𝓛` and is parallel to its
cuts. -/
theorem IsParallelSystem.internal {𝓛 : Set (Set V)} (h : IsParallelSystem 𝓛) {Z : Set V}
    (hZ : Z.Nonempty) (hZc : Zᶜ.Nonempty) (hmem : Z ∉ 𝓛) (hpar : ∀ X ∈ 𝓛, ¬ Transversal Z X) :
    IsBundle 𝓛 (neighborsOf 𝓛 Z) ∧
      ∀ B, IsBundle 𝓛 B → B ≠ neighborsOf 𝓛 Z → ∀ Y ∈ B, ∀ Y' ∈ B, ¬ Separates Z Y Y' := by
  have hOZ := h.isOrientation_sidesWithin hZ hZc hmem hpar
  have htops := h.tops_sidesWithin hZ hZc hmem hpar
  refine ⟨h.isBundle_iff.2 ⟨_, hOZ, htops⟩, fun B hB hne => ?_⟩
  obtain ⟨O, hO, rfl⟩ := h.isBundle_iff.1 hB
  -- A bundle with branches on both sides of the cut has the orientation that the cut gives.
  have key : ∀ Y ∈ tops O, ∀ Y' ∈ tops O, Y ⊆ Z → Y' ⊆ Zᶜ → False := by
    intro Y hY Y' hY' hYZ hYZ'
    refine hne ?_
    rw [← htops, hOZ.eq_of_subset hO]
    rintro W ⟨hW, hWZ | hWZ⟩
    · by_contra hWO
      have hWc := (hO.compl_iff W hW).2 hWO
      have h₁ : Zᶜ ⊆ Wᶜ := Set.compl_subset_compl.2 hWZ
      have h₂ : Wᶜ ⊆ Zᶜ := (hY'.le_of_ge hWc (hYZ'.trans h₁)).trans hYZ'
      exact hmem (hWZ.antisymm (Set.compl_subset_compl.1 h₂) ▸ hW)
    · by_contra hWO
      have hWc := (hO.compl_iff W hW).2 hWO
      have h₁ : Z ⊆ Wᶜ := Set.subset_compl_comm.1 hWZ
      have h₂ : Wᶜ ⊆ Z := (hY.le_of_ge hWc (hYZ.trans h₁)).trans hYZ
      exact hmem (h₂.antisymm h₁ ▸ h.compl_mem W hW)
  rintro Y hY Y' hY' (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
  · exact key Y hY Y' hY' h₁ h₂
  · exact key Y' hY' Y hY h₂ h₁

/-- `(Z, Zᶜ)` is a t-cut: a minimum cut transversal to some minimum cut. -/
def WeightedGraph.IsTCut (G : WeightedGraph V E) (Z : Set V) : Prop :=
  G.IsMinCut Z ∧ ∃ Y, G.IsMinCut Y ∧ Transversal Z Y

theorem WeightedGraph.IsMinCut.isPCut_or_isTCut {G : WeightedGraph V E} {X : Set V} (hX : G.IsMinCut X) :
    G.IsPCut X ∨ G.IsTCut X := by
  by_cases h : ∃ Y, G.IsMinCut Y ∧ Transversal X Y
  · exact Or.inr ⟨hX, h⟩
  · push Not at h
    exact Or.inl ⟨hX, h⟩

theorem WeightedGraph.IsPCut.not_isTCut {G : WeightedGraph V E} {X : Set V} (hX : G.IsPCut X) : ¬ G.IsTCut X :=
  fun ⟨_, Y, hY, hXY⟩ => hX.2 Y hY hXY

theorem WeightedGraph.IsTCut.not_mem_pSystem {G : WeightedGraph V E} {Z : Set V} (hZ : G.IsTCut Z) :
    Z ∉ pSystem G := fun h => by
  obtain ⟨Y, hY, hZY⟩ := hZ.2
  exact h.2 Y hY hZY

theorem WeightedGraph.IsTCut.not_transversal {G : WeightedGraph V E} {Z : Set V} (hZ : G.IsTCut Z) :
    ∀ X ∈ pSystem G, ¬ Transversal Z X := fun _ hX h => hX.2 Z hZ.1 h.symm

/-- The t-cut `(Z, Zᶜ)` is internal for the bundle `B` of p-cuts: `B` consists of the p-cuts that
neighbor it. -/
def WeightedGraph.IsInternal (G : WeightedGraph V E) (B : Set (Set V)) (Z : Set V) : Prop :=
  G.IsTCut Z ∧ B = neighborsOf (pSystem G) Z

/-- **Every t-cut is internal for one bundle of p-cuts** (`internal-tcut`), p. 296. -/
theorem existsUnique_isInternal [Finite V] (G : WeightedGraph V E) {Z : Set V} (hZ : G.IsTCut Z) :
    ∃! B, IsBundle (pSystem G) B ∧ G.IsInternal B Z := by
  have h := isParallelSystem_pSystem G
  refine ⟨neighborsOf (pSystem G) Z, ⟨?_, hZ, rfl⟩, fun B hB => hB.2.2⟩
  exact (h.internal hZ.1.1 hZ.1.2.1 hZ.not_mem_pSystem hZ.not_transversal).1

/-- **A t-cut has neighboring p-cuts on both sides** (`internal-both`), p. 296. The paper selects "all the
cuts that neighbor `R` (on both sides)" and does not say why there are any. A minimum cut transversal to
`(Z, Zᶜ)` separates two vertices of `Z`, so that a p-cut separates them (`exists_pCut_of_isMinCut`), and one
of its sides is contained in `Z`. -/
theorem WeightedGraph.IsTCut.exists_neighbors [Finite V] [Finite E] {G : WeightedGraph V E}
    (hw : G.Positive) {Z : Set V} (hZ : G.IsTCut Z) :
    (∃ Y ∈ neighborsOf (pSystem G) Z, Y ⊆ Z) ∧ ∃ Y ∈ neighborsOf (pSystem G) Z, Y ⊆ Zᶜ := by
  have h := isParallelSystem_pSystem G
  have hO := h.isOrientation_sidesWithin hZ.1.1 hZ.1.2.1 hZ.not_mem_pSystem hZ.not_transversal
  have htops := h.tops_sidesWithin hZ.1.1 hZ.1.2.1 hZ.not_mem_pSystem hZ.not_transversal
  obtain ⟨T, hT, h₁, h₂, h₃, h₄⟩ := hZ.2
  have key : ∀ W : Set V, (W = Z ∨ W = Zᶜ) → (W ∩ T).Nonempty → (W ∩ Tᶜ).Nonempty →
      ∃ Y ∈ neighborsOf (pSystem G) Z, Y ⊆ W := by
    rintro W hW ⟨x, hxW, hxT⟩ ⟨y, hyW, hyT⟩
    obtain ⟨X, hX, hxX, hyX⟩ := exists_pCut_of_isMinCut hw hT hxT hyT
    have hWX : ¬ Transversal W X := by
      rcases hW with rfl | rfl
      · exact hZ.not_transversal X hX
      · exact fun h' => hZ.not_transversal X hX (transversal_compl_left.1 h')
    -- A side of the p-cut is contained in `W`.
    obtain ⟨X', hX', hXW, hne⟩ : ∃ X' ∈ pSystem G, X' ⊆ W ∧ X'.Nonempty := by
      by_cases h' : (Wᶜ ∩ X).Nonempty
      · refine ⟨Xᶜ, h.compl_mem X hX, fun z hz => by_contra fun hzW => ?_, y, hyX⟩
        exact hWX ⟨⟨x, hxW, hxX⟩, ⟨y, hyW, hyX⟩, h', z, hzW, hz⟩
      · exact ⟨X, hX, fun z hz => by_contra fun hzW => h' ⟨z, hzW, hz⟩, x, hxX⟩
    have hmem : X' ∈ sidesWithin (pSystem G) Z := ⟨hX', by
      rcases hW with rfl | rfl
      · exact Or.inl hXW
      · exact Or.inr hXW⟩
    obtain ⟨Y, hY, hXY⟩ := hO.exists_tops h hmem
    rw [htops] at hY
    refine ⟨Y, hY, ?_⟩
    -- The neighboring side is contained in `Z` or in `Zᶜ`, and meets `W`.
    obtain ⟨z, hz⟩ := hne
    rcases hW with rfl | rfl <;> rcases hY.1 with hYZ | hYZ
    · exact hYZ
    · exact absurd (hXW hz) (hYZ (hXY hz))
    · exact absurd (hYZ (hXY hz)) (hXW hz)
    · exact hYZ
  exact ⟨key Z (Or.inl rfl) h₁ h₂, key Zᶜ (Or.inr rfl) h₃ h₄⟩

end Dinitz1976
