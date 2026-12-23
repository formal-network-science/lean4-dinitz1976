module

public import Dinitz1976.Parallel.Tree
public import Dinitz1976.Quadrangle

/-! # Section 2: the structural tree of the p-cuts of a graph

The construction of the paper merges the vertices attributed to each bundle, adds a vertex for each
bundle to which no vertex is attributed, and replaces an edge `{v₁, v₂}` of the graph by the edges
`{x_{S_i}, x_{S_{i+1}}}` along the bundles between `v₁` and `v₂`. Here `S_i` is the bundle of the `i`-th
cut `(X_i, X_iᶜ)` that separates `v₁` from `v₂` and its side `X_i`, and `S_{i+1}` that of the cut and
its side `X_iᶜ` (`IsParallelSystem.chain_consecutive`). -/

@[expose] public section

namespace Dinitz1976

universe u v

variable {V : Type u} {E : Type v} (G : WeightedGraph V E)

/-- The edges of `G` whose sequence of edges contains `{x_B, x_B'}`: the edges `{v₁, v₂}` for which a
p-cut `(X, Xᶜ)` separates `v₁ ∈ X` from `v₂`, `B` is the bundle of this cut on the side `X`, and `B'` its
bundle on the side `Xᶜ`. -/
def routedEdges (B B' : Bundle (pSystem G)) : Set E :=
  {e | ∃ v₁ v₂, G.ends e = s(v₁, v₂) ∧ ∃ X ∈ chain (pSystem G) v₁ v₂,
    B.1 = branches (pSystem G) X ∧ B'.1 = branches (pSystem G) Xᶜ}

/-- The graph `Δ` that the paper constructs from `G`: two bundles are joined when the sequence of some
edge of `G` contains the edge that joins them. -/
def constructedTree : SimpleGraph (Bundle (pSystem G)) :=
  SimpleGraph.fromRel fun B B' => (routedEdges G B B').Nonempty

variable {G}

theorem transversal_compl_left {X Y : Set V} : Transversal Xᶜ Y ↔ Transversal X Y := by
  unfold Transversal
  rw [compl_compl]
  tauto

theorem Transversal.symm {X Y : Set V} (h : Transversal X Y) : Transversal Y X := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  exact ⟨Set.inter_comm X Y ▸ h₁, Set.inter_comm Xᶜ Y ▸ h₃, Set.inter_comm X Yᶜ ▸ h₂,
    Set.inter_comm Xᶜ Yᶜ ▸ h₄⟩

theorem transversal_comm {X Y : Set V} : Transversal X Y ↔ Transversal Y X := ⟨.symm, .symm⟩

theorem transversal_compl_right {X Y : Set V} : Transversal X Yᶜ ↔ Transversal X Y := by
  rw [transversal_comm, transversal_compl_left, transversal_comm]

theorem isPCut_compl_iff {X : Set V} : G.IsPCut Xᶜ ↔ G.IsPCut X := by
  unfold WeightedGraph.IsPCut
  simp only [WeightedGraph.isMinCut_compl_iff, transversal_compl_left]

variable (G) in
/-- The p-cuts of a graph are a finite system of parallel cuts. -/
theorem isParallelSystem_pSystem [Finite V] : IsParallelSystem (pSystem G) where
  finite := Set.toFinite _
  compl_mem _ hX := isPCut_compl_iff.2 hX
  nonempty _ hX := hX.1.1
  parallel _ hX Y hY := hX.2 Y hY.1

/-- A cut of a parallel system is determined by its two bundles. -/
theorem IsParallelSystem.eq_of_branches_eq {𝓛 : Set (Set V)} (h : IsParallelSystem 𝓛) {X Y : Set V}
    (hX : X ∈ 𝓛) (h₁ : branches 𝓛 X = branches 𝓛 Y)
    (h₂ : branches 𝓛 Xᶜ = branches 𝓛 Yᶜ) : X = Y := by
  have hne := (h.bundles_of_cut hX).1
  have hmem : ∀ {A : Set V}, Aᶜ ∈ branches 𝓛 A ∧ A ∈ branches 𝓛 Aᶜ := fun {A} =>
    ⟨Or.inl rfl, Or.inl (compl_compl A).symm⟩
  have hY₁ : Yᶜ ∈ branches 𝓛 X := by rw [h₁]; exact hmem.1
  have hY₂ : Y ∈ branches 𝓛 Xᶜ := by rw [h₂]; exact hmem.2
  have he := h.shared_cut_unique (Or.inl ⟨X, hX, rfl⟩) (Or.inl ⟨Xᶜ, h.compl_mem X hX, rfl⟩) hne
    ⟨Or.inr hmem.1, Or.inl hmem.2⟩ ⟨Or.inr hY₁, Or.inl hY₂⟩
  rcases Sym2.eq_iff.1 he with ⟨he, -⟩ | ⟨he, -⟩
  · exact he
  · exact absurd (by rw [he, compl_compl, ← h₁, he]) hne

/-- The edges routed through the two bundles of a p-cut are the edges of this cut. -/
theorem routedEdges_eq [Finite V] {X : Set V} (hX : G.IsPCut X) {B B' : Bundle (pSystem G)}
    (hB : B.1 = branches (pSystem G) X) (hB' : B'.1 = branches (pSystem G) Xᶜ) :
    routedEdges G B B' = G.cutEdges X := by
  have h := isParallelSystem_pSystem G
  ext e
  constructor
  · rintro ⟨v₁, v₂, he, Y, ⟨hY, hv₁, hv₂⟩, h₁, h₂⟩
    obtain rfl := h.eq_of_branches_eq hX (hB.symm.trans h₁) (hB'.symm.trans h₂)
    exact ⟨v₁, hv₁, v₂, hv₂, he⟩
  · rintro ⟨v₁, hv₁, v₂, hv₂, he⟩
    exact ⟨v₁, v₂, he, X, ⟨hX, hv₁, hv₂⟩, hB, hB'⟩

theorem structuralTree_adj_iff_exists {𝓛 : Set (Set V)} (h : IsParallelSystem 𝓛) {B B' : Bundle 𝓛} :
    (structuralTree 𝓛).Adj B B' ↔ ∃ X ∈ 𝓛, B.1 = branches 𝓛 X ∧ B'.1 = branches 𝓛 Xᶜ := by
  rw [structuralTree_adj_iff h]
  constructor
  · rintro ⟨X, hX, hX'⟩
    obtain ⟨hX𝓛, h₁⟩ := h.eq_branches_of_mem B.2 hX
    exact ⟨Xᶜ, h.compl_mem X hX𝓛, h₁, (h.eq_branches_of_mem B'.2 hX').2⟩
  · rintro ⟨X, hX, h₁, h₂⟩
    exact ⟨Xᶜ, h₁ ▸ Or.inl rfl, h₂ ▸ Or.inl rfl⟩

theorem constructedTree_adj_iff [Finite V] (hG : G.Connected) {B B' : Bundle (pSystem G)} :
    (constructedTree G).Adj B B' ↔
      ∃ X, G.IsPCut X ∧ B.1 = branches (pSystem G) X ∧ B'.1 = branches (pSystem G) Xᶜ := by
  have h := isParallelSystem_pSystem G
  rw [constructedTree, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, ⟨e, v₁, v₂, -, X, hX, h₁, h₂⟩ | ⟨e, v₁, v₂, -, X, hX, h₁, h₂⟩⟩
    · exact ⟨X, hX.1, h₁, h₂⟩
    · exact ⟨Xᶜ, h.compl_mem X hX.1, h₂, by rw [compl_compl, h₁]⟩
  · rintro ⟨X, hX, h₁, h₂⟩
    refine ⟨fun he => (h.bundles_of_cut hX).1 (by rw [← h₁, ← h₂, he]), Or.inl ?_⟩
    rw [routedEdges_eq hX h₁ h₂]
    exact (WeightedGraph.connected_iff.1 hG).2 X hX.1.1 hX.1.2.1

theorem constructedTree_eq [Finite V] (hG : G.Connected) :
    constructedTree G = structuralTree (pSystem G) := by
  ext B B'
  rw [constructedTree_adj_iff hG, structuralTree_adj_iff_exists (isParallelSystem_pSystem G)]
  rfl

/-- **Proposition, (a)** (`pcuts-construction-a`), p. 296. The graph that the paper constructs is a tree,
and the weights of the edges of `G` merged into each of its edges add up to `ĉ`. -/
theorem constructedTree_isTree [Finite V] (hG : G.Connected) :
    (constructedTree G).IsTree ∧ ∀ B B', (constructedTree G).Adj B B' →
      ∑ᶠ e ∈ routedEdges G B B', G.weight e = G.minWeight := by
  constructor
  · rw [constructedTree_eq hG]
    exact (isParallelSystem_pSystem G).structuralTree_isTree
  · intro B B' hadj
    obtain ⟨X, hX, h₁, h₂⟩ := (constructedTree_adj_iff hG).1 hadj
    rw [routedEdges_eq hX h₁ h₂]
    exact hX.1.cutWeight_eq

/-- **Proposition, (b)** (`pcuts-construction-b`), p. 296. The vertices of the constructed graph are the
bundles, and its edges are the pairs of bundles that share a p-cut: each p-cut gives one edge, and each
edge comes from one p-cut. -/
theorem constructedTree_edges [Finite V] (hG : G.Connected) :
    constructedTree G = structuralTree (pSystem G) ∧
      ∀ B B', (constructedTree G).Adj B B' ↔
        ∃! X, G.IsPCut X ∧ B.1 = branches (pSystem G) X ∧ B'.1 = branches (pSystem G) Xᶜ := by
  refine ⟨constructedTree_eq hG, fun B B' => (constructedTree_adj_iff hG).trans ⟨?_, ?_⟩⟩
  · rintro ⟨X, hX, h₁, h₂⟩
    refine ⟨X, ⟨hX, h₁, h₂⟩, ?_⟩
    rintro Y ⟨hY, h₃, h₄⟩
    exact (isParallelSystem_pSystem G).eq_of_branches_eq hY (h₃.symm.trans h₁) (h₄.symm.trans h₂)
  · rintro ⟨X, hX, -⟩
    exact ⟨X, hX⟩

/-- **The cuts of the constructed tree** (`pcuts-constructed-cuts`), p. 296: `ĉ(Δ) = ĉ(G)`, and the proper
cuts of `Δ`, its minimum cuts, its p-cuts and its one-edge cuts are the same. -/
theorem constructedTree_cuts [Finite V] [Finite E] [Nontrivial V] (hG : G.Connected) (hw : G.Positive) :
    (cPlant (constructedTree G) G.minWeight).minWeight = G.minWeight ∧
      (cPlant (constructedTree G) G.minWeight).properCuts =
        (cPlant (constructedTree G) G.minWeight).minCuts ∧
      (cPlant (constructedTree G) G.minWeight).minCuts =
        (cPlant (constructedTree G) G.minWeight).pCuts ∧
      ∀ X, (cPlant (constructedTree G) G.minWeight).IsProperCut X ↔
        ∃ e, cutEdgeSet (constructedTree G) X = {e} := by
  have h := isParallelSystem_pSystem G
  have : Finite (Bundle (pSystem G)) := h.finite_bundle
  have hT := (constructedTree_isTree hG).1
  obtain ⟨Z, hZ⟩ := G.exists_isMinCut
  have hpos : 0 < G.minWeight := hZ.cutWeight_eq ▸ hG.cutWeight_pos hw hZ.1 hZ.2.1
  -- A minimum cut separates two vertices, a p-cut separates them too, and it gives two bundles.
  have : Nontrivial (Bundle (pSystem G)) := by
    obtain ⟨a, ha⟩ := hZ.1
    obtain ⟨b, hb⟩ := hZ.2.1
    obtain ⟨X, hX, -⟩ := exists_pCut_of_isMinCut hw hZ ha hb
    exact ⟨bundleOf (𝓛 := pSystem G) hX, bundleOf (h.compl_mem X hX),
      fun he => (h.bundles_of_cut hX).1 (congr_arg Subtype.val he)⟩
  obtain ⟨h₁, h₂, h₃, -⟩ := tree_cuts hT hpos
  exact ⟨(isPlant_of_isTree hT).minWeight_eq hpos, h₁, h₂, h₃⟩

/-- **Proposition on the structure of the system of p-cuts** (`pcuts`), p. 293, proved on p. 296. -/
theorem pcuts_structure [Finite V] (G : WeightedGraph V E) (hG : G.Connected) :
    ∃ (W : Type u) (_ : Finite W) (Δ : SimpleGraph W) (ψ : V → W), Δ.IsTree ∧
      (∀ e, (cPlant Δ G.minWeight).weight e = G.minWeight) ∧
      (∀ v₁ v₂, ψ v₁ = ψ v₂ ↔ ∀ X, G.IsPCut X → (v₁ ∈ X ↔ v₂ ∈ X)) ∧
      Set.BijOn (pullCut ψ) (cPlant Δ G.minWeight).properCuts G.pCuts := by
  have h := isParallelSystem_pSystem G
  have hT := (constructedTree_isTree hG).1
  refine ⟨Bundle (pSystem G), h.finite_bundle, constructedTree G, h.psi, hT, fun e => ?_,
    (h.psi_star G.minWeight).1, ?_⟩
  · simp [cPlant, not_isCyclicEdge_of_isTree hT]
  · rw [constructedTree_eq hG]
    exact (h.psi_star _).2.1

end Dinitz1976
