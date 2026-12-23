module

public import Dinitz1976.Basic.Combinatorics.SimpleGraph.Cut
public import Dinitz1976.Defs
public import Mathlib.Data.EReal.Basic

/-! # Section 1: cuts and minimum cuts

The weight `c(A, B)` of the edges between two sets of vertices and its rules, the connected graphs by
their cuts, the existence of minimum cuts, and the claim of pp. 290-291 that a minimum cut is proper.

The paper gives the infinite weight to a cut with an empty side. `extCutWeight` is this weight, and
`isMinCut_iff_extCutWeight` says that, on two vertices or more, the minimum cuts for it are the
minimum cuts of `WeightedGraph.IsMinCut`. -/

@[expose] public section

namespace Dinitz1976

universe u v

variable {V : Type u} {E : Type v}

namespace WeightedGraph

variable {G : WeightedGraph V E} {A A' B B' X Y : Set V}

/-! ### The edges between two sets of vertices -/

theorem edgesBetween_comm (A B : Set V) : G.edgesBetween A B = G.edgesBetween B A := by
  ext e
  constructor <;> rintro ⟨x, hx, y, hy, h⟩ <;> exact ⟨y, hy, x, hx, h.trans Sym2.eq_swap⟩

theorem edgesBetween_union_left :
    G.edgesBetween (A ∪ A') B = G.edgesBetween A B ∪ G.edgesBetween A' B := by
  ext e
  constructor
  · rintro ⟨x, hx | hx, y, hy, h⟩
    · exact Or.inl ⟨x, hx, y, hy, h⟩
    · exact Or.inr ⟨x, hx, y, hy, h⟩
  · rintro (⟨x, hx, y, hy, h⟩ | ⟨x, hx, y, hy, h⟩)
    · exact ⟨x, Or.inl hx, y, hy, h⟩
    · exact ⟨x, Or.inr hx, y, hy, h⟩

theorem edgesBetween_mono (hA : A ⊆ A') (hB : B ⊆ B') : G.edgesBetween A B ⊆ G.edgesBetween A' B' :=
  fun _ ⟨x, hx, y, hy, h⟩ => ⟨x, hA hx, y, hB hy, h⟩

theorem disjoint_edgesBetween (h : Disjoint A A') (hB : Disjoint A B) :
    Disjoint (G.edgesBetween A B) (G.edgesBetween A' B) := by
  rw [Set.disjoint_left]
  rintro e ⟨x, hx, y, hy, h₁⟩ ⟨x', hx', y', hy', h₂⟩
  rcases Sym2.eq_iff.1 (h₁.symm.trans h₂) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Set.disjoint_left.1 h hx hx'
  · exact Set.disjoint_left.1 hB hx hy'

@[simp]
theorem edgesBetween_empty_left : G.edgesBetween ∅ B = ∅ := by
  ext e
  simp [edgesBetween]

/-! ### The weight between two sets of vertices -/

theorem between_comm (A B : Set V) : G.between A B = G.between B A := by
  rw [between, between, edgesBetween_comm]

@[simp]
theorem between_empty_left : G.between ∅ B = 0 := by simp [between]

@[simp]
theorem between_empty_right : G.between A ∅ = 0 := by rw [between_comm, between_empty_left]

theorem between_nonneg (hw : G.Positive) (A B : Set V) : 0 ≤ G.between A B :=
  finsum_nonneg fun e => finsum_nonneg fun _ => (hw e).le

theorem between_union_left [Finite E] (h : Disjoint A A') (hB : Disjoint A B) :
    G.between (A ∪ A') B = G.between A B + G.between A' B := by
  rw [between, edgesBetween_union_left,
    finsum_mem_union (disjoint_edgesBetween h hB) (Set.toFinite _) (Set.toFinite _)]
  rfl

theorem between_union_right [Finite E] (h : Disjoint B B') (hB : Disjoint A B) :
    G.between A (B ∪ B') = G.between A B + G.between A B' := by
  rw [between_comm, between_union_left h hB.symm, between_comm B, between_comm B']

/-- The weight between two disjoint sets of vertices is at least that between subsets of them. -/
theorem between_mono [Finite E] (hw : G.Positive) (hA : A ⊆ A') (hB : B ⊆ B') (h : Disjoint A' B') :
    G.between A B ≤ G.between A' B' := by
  have h₁ : G.between A' B' = G.between A B' + G.between (A' \ A) B' := by
    rw [← between_union_left Set.disjoint_sdiff_right (h.mono_left hA), Set.union_sdiff_cancel hA]
  have h₂ : G.between A B' = G.between A B + G.between A (B' \ B) := by
    rw [← between_union_right Set.disjoint_sdiff_right (h.mono hA hB), Set.union_sdiff_cancel hB]
  have := between_nonneg hw (A' \ A) B'
  have := between_nonneg hw A (B' \ B)
  linarith

theorem between_pos_iff [Finite E] (hw : G.Positive) :
    0 < G.between A B ↔ (G.edgesBetween A B).Nonempty := by
  constructor
  · intro h
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [between, hne] at h
  · rintro ⟨e, he⟩
    rw [between, finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)]
    exact Finset.sum_pos (fun e _ => hw e) ⟨e, by simpa using he⟩

theorem between_eq_zero_iff [Finite E] (hw : G.Positive) :
    G.between A B = 0 ↔ G.edgesBetween A B = ∅ := by
  rw [← Set.not_nonempty_iff_eq_empty, ← between_pos_iff hw, not_lt]
  exact ⟨fun h => h.le, fun h => le_antisymm h (between_nonneg hw _ _)⟩

/-! ### The weight of a cut -/

theorem cutEdges_compl (X : Set V) : G.cutEdges Xᶜ = G.cutEdges X := by
  rw [cutEdges, cutEdges, compl_compl, edgesBetween_comm]

theorem cutWeight_compl (X : Set V) : G.cutWeight Xᶜ = G.cutWeight X := by
  rw [cutWeight, cutWeight, compl_compl, between_comm]

theorem mem_cutEdges_iff {e : E} : e ∈ G.cutEdges X ↔ Sym2.Crosses X (G.ends e) := Iff.rfl

/-- The weight of a cut whose complementary side is `B ∪ C`. -/
theorem cutWeight_eq_add [Finite E] {C : Set V} (hX : Xᶜ = B ∪ C) (hBC : Disjoint B C) :
    G.cutWeight X = G.between X B + G.between X C := by
  rw [cutWeight, hX, between_union_right hBC]
  exact (Set.disjoint_compl_right_iff_subset.2 subset_rfl).mono_right
    (hX ▸ Set.subset_union_left)

theorem IsMinCut.compl (hX : G.IsMinCut X) : G.IsMinCut Xᶜ :=
  ⟨hX.2.1, by rw [compl_compl]; exact hX.1, fun Y hY hYc => cutWeight_compl X ▸ hX.2.2 Y hY hYc⟩

theorem isMinCut_compl_iff : G.IsMinCut Xᶜ ↔ G.IsMinCut X :=
  ⟨fun h => compl_compl X ▸ h.compl, IsMinCut.compl⟩

/-- The weight of a minimum cut is `ĉ(G)`. -/
theorem IsMinCut.cutWeight_eq (hX : G.IsMinCut X) : G.cutWeight X = G.minWeight := by
  have h : IsLeast {w | ∃ X : Set V, X.Nonempty ∧ Xᶜ.Nonempty ∧ G.cutWeight X = w}
      (G.cutWeight X) := by
    refine ⟨⟨X, hX.1, hX.2.1, rfl⟩, ?_⟩
    rintro w ⟨Y, hY, hYc, rfl⟩
    exact hX.2.2 Y hY hYc
  exact h.csInf_eq.symm

/-- A graph with two vertices or more has a minimum cut. -/
theorem exists_isMinCut [Finite V] [Nontrivial V] (G : WeightedGraph V E) : ∃ X, G.IsMinCut X := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne V
  obtain ⟨X, hX, hmin⟩ := Set.exists_min_image {X : Set V | X.Nonempty ∧ Xᶜ.Nonempty} G.cutWeight
    (Set.toFinite _) ⟨{a}, ⟨a, rfl⟩, ⟨b, hab.symm⟩⟩
  exact ⟨X, hX.1, hX.2, fun Y hY hYc => hmin Y ⟨hY, hYc⟩⟩

theorem minWeight_le [Finite V] (hX : X.Nonempty) (hXc : Xᶜ.Nonempty) :
    G.minWeight ≤ G.cutWeight X := by
  obtain ⟨a, ha⟩ := hX
  obtain ⟨b, hb⟩ := hXc
  have : Nontrivial V := ⟨a, b, fun h => hb (h ▸ ha)⟩
  obtain ⟨Y, hY⟩ := G.exists_isMinCut
  exact hY.cutWeight_eq ▸ hY.2.2 X ⟨a, ha⟩ ⟨b, hb⟩

theorem isMinCut_iff [Finite V] :
    G.IsMinCut X ↔ X.Nonempty ∧ Xᶜ.Nonempty ∧ G.cutWeight X = G.minWeight :=
  ⟨fun h => ⟨h.1, h.2.1, h.cutWeight_eq⟩,
    fun h => ⟨h.1, h.2.1, fun _ hY hYc => h.2.2 ▸ minWeight_le hY hYc⟩⟩

variable (G) in
open Classical in
/-- The weight of a cut with the paper's convention: infinite when a side is empty. -/
noncomputable def extCutWeight (X : Set V) : EReal :=
  if X = ∅ ∨ Xᶜ = ∅ then ⊤ else (G.cutWeight X : EReal)

/-- **The convention on empty sides** (`min-convention`), p. 290. On two vertices or more, the minimum cuts
are the cuts whose weight is least when a cut with an empty side has infinite weight. -/
theorem isMinCut_iff_extCutWeight [Nontrivial V] (X : Set V) :
    G.IsMinCut X ↔ ∀ Y, G.extCutWeight X ≤ G.extCutWeight Y := by
  have key : ∀ Y : Set V, Y.Nonempty → Yᶜ.Nonempty → G.extCutWeight Y = (G.cutWeight Y : EReal) :=
    fun Y hY hYc => by rw [extCutWeight, ite_eq_right (by simp [hY.ne_empty, hYc.ne_empty])]
  constructor
  · intro h Y
    by_cases hY : Y = ∅ ∨ Yᶜ = ∅
    · rw [extCutWeight, extCutWeight, ite_eq_left hY]
      exact le_top
    · push Not at hY
      rw [key X h.1 h.2.1, key Y hY.1 hY.2]
      exact_mod_cast h.2.2 Y hY.1 hY.2
  · intro h
    have hX : ¬ (X = ∅ ∨ Xᶜ = ∅) := by
      intro hX
      obtain ⟨a, b, hab⟩ := exists_pair_ne V
      have := h {a}
      rw [key {a} ⟨a, rfl⟩ ⟨b, hab.symm⟩, extCutWeight, ite_eq_left hX] at this
      exact absurd this (not_le.2 (EReal.coe_lt_top _))
    push Not at hX
    refine ⟨hX.1, hX.2, fun Y hY hYc => ?_⟩
    have := h Y
    rw [key X hX.1 hX.2, key Y hY hYc] at this
    exact_mod_cast this

/-! ### Connected graphs -/

theorem graphOn_adj {F : Set E} {x y : V} :
    (G.graphOn F).Adj x y ↔ (∃ e ∈ F, G.ends e = s(x, y)) ∧ x ≠ y := by
  simp [graphOn, SimpleGraph.fromEdgeSet_adj]

/-- A graph is connected when it has a vertex and every cut with nonempty sides has an edge. -/
theorem connected_iff :
    G.Connected ↔ Nonempty V ∧ ∀ X : Set V, X.Nonempty → Xᶜ.Nonempty → (G.cutEdges X).Nonempty := by
  rw [Connected, SimpleGraph.connected_iff_forall_exists_adj]
  refine and_congr_right fun _ => forall₃_congr fun X _ _ => ?_
  constructor
  · rintro ⟨x, hx, y, hy, h⟩
    obtain ⟨⟨e, -, he⟩, -⟩ := graphOn_adj.1 h
    exact ⟨e, x, hx, y, hy, he⟩
  · rintro ⟨e, x, hx, y, hy, he⟩
    exact ⟨x, hx, y, hy, graphOn_adj.2 ⟨⟨e, Set.mem_univ _, he⟩, fun h => hy (h ▸ hx)⟩⟩

theorem Connected.cutWeight_pos [Finite E] (hG : G.Connected) (hw : G.Positive) (hX : X.Nonempty)
    (hXc : Xᶜ.Nonempty) : 0 < G.cutWeight X :=
  (between_pos_iff hw).2 ((connected_iff.1 hG).2 X hX hXc)

theorem Connected.minWeight_pos [Finite V] [Nontrivial V] [Finite E] (hG : G.Connected)
    (hw : G.Positive) : 0 < G.minWeight := by
  obtain ⟨X, hX⟩ := G.exists_isMinCut
  exact hX.cutWeight_eq ▸ hG.cutWeight_pos hw hX.1 hX.2.1

/-! ### Proper cuts -/

theorem not_adj_graphOn_compl_cutEdges {x y : V} (hx : x ∈ X) (hy : y ∈ Xᶜ) :
    ¬ (G.graphOn (G.cutEdges X)ᶜ).Adj x y := by
  rw [graphOn_adj]
  rintro ⟨⟨e, he, hxy⟩, -⟩
  exact he ⟨x, hx, y, hy, hxy⟩

/-- A cut with nonempty sides is proper when any two vertices on one side are joined by a walk that uses
no edge of the cut. -/
theorem isProperCut_iff_reachable (hX : X.Nonempty) (hXc : Xᶜ.Nonempty) :
    G.IsProperCut X ↔ (∀ x ∈ X, ∀ y ∈ X, (G.graphOn (G.cutEdges X)ᶜ).Reachable x y) ∧
      ∀ x ∈ Xᶜ, ∀ y ∈ Xᶜ, (G.graphOn (G.cutEdges X)ᶜ).Reachable x y :=
  SimpleGraph.card_connectedComponent_eq_two_iff hX hXc
    fun _ hx _ hy => not_adj_graphOn_compl_cutEdges hx hy

/-- The sides of a proper cut of a connected graph are nonempty. -/
theorem IsProperCut.nonempty (hG : G.Connected) (hX : G.IsProperCut X) : X.Nonempty ∧ Xᶜ.Nonempty := by
  by_contra hcon
  have hempty : G.cutEdges X = ∅ := by
    rw [not_and_or, Set.not_nonempty_iff_eq_empty, Set.not_nonempty_iff_eq_empty] at hcon
    rcases hcon with rfl | h
    · exact edgesBetween_empty_left
    · rw [← cutEdges_compl, h]
      exact edgesBetween_empty_left
  rw [IsProperCut, hempty, Set.compl_empty, Nat.card_eq_two_iff] at hX
  obtain ⟨C, D, hCD, -⟩ := hX
  have := hG.preconnected.subsingleton_connectedComponent
  exact hCD (Subsingleton.elim _ _)

theorem isProperCut_compl_iff : G.IsProperCut Xᶜ ↔ G.IsProperCut X := by
  rw [IsProperCut, IsProperCut, cutEdges_compl]

/-- One side of a minimum cut is connected: its vertices are joined by walks that use no edge of the
cut. -/
theorem IsMinCut.reachable [Finite E] (hG : G.Connected) (hw : G.Positive) (hX : G.IsMinCut X)
    {x y : V} (hx : x ∈ X) (hy : y ∈ X) : (G.graphOn (G.cutEdges X)ᶜ).Reachable x y := by
  by_contra hxy
  set H := G.graphOn (G.cutEdges X)ᶜ
  let A : Set V := {z | z ∈ X ∧ H.Reachable x z}
  let B : Set V := {z | z ∈ X ∧ ¬ H.Reachable x z}
  have hAB : Disjoint A B := Set.disjoint_left.2 fun z hA hB => hB.2 hA.2
  have hunion : A ∪ B = X := by
    ext z
    by_cases h : H.Reachable x z <;> simp [A, B, h]
  have hAX : A ⊆ X := fun z hz => hz.1
  have hBX : B ⊆ X := fun z hz => hz.1
  have hAc : Disjoint A Xᶜ := Set.disjoint_compl_right_iff_subset.2 hAX
  have hBc : Disjoint B Xᶜ := Set.disjoint_compl_right_iff_subset.2 hBX
  have hzero : G.between A B = 0 := by
    rw [between_eq_zero_iff hw, Set.eq_empty_iff_forall_notMem]
    rintro e ⟨a, ha, b, hb, he⟩
    refine hb.2 (ha.2.trans (SimpleGraph.Adj.reachable (graphOn_adj.2 ⟨⟨e, ?_, he⟩, ?_⟩)))
    · intro hcut
      rw [mem_cutEdges_iff, he, Sym2.crosses_mk] at hcut
      exact hcut ⟨fun _ => hb.1, fun _ => ha.1⟩
    · rintro rfl
      exact hb.2 ha.2
  have hcA : Aᶜ = B ∪ Xᶜ := by
    ext z
    by_cases hz : z ∈ X <;> by_cases h : H.Reachable x z <;> simp [A, B, hz, h]
  have hcB : Bᶜ = A ∪ Xᶜ := by
    ext z
    by_cases hz : z ∈ X <;> by_cases h : H.Reachable x z <;> simp [A, B, hz, h]
  have h1 : G.cutWeight A = G.between A Xᶜ := by rw [cutWeight_eq_add hcA hBc, hzero, zero_add]
  have h2 : G.cutWeight B = G.between B Xᶜ := by
    rw [cutWeight_eq_add hcB hAc, between_comm B A, hzero, zero_add]
  have h3 : G.cutWeight X = G.between A Xᶜ + G.between B Xᶜ := by
    rw [cutWeight, ← between_union_left hAB hAc, hunion]
  have hyB : y ∈ B := ⟨hy, hxy⟩
  have hxA : x ∈ A := ⟨hx, .refl x⟩
  have h4 := hX.2.2 A ⟨x, hxA⟩ ⟨y, fun h => hxy h.2⟩
  have h5 := hG.cutWeight_pos hw ⟨y, hyB⟩ ⟨x, fun h => h.2 hxA.2⟩
  linarith

/-- **A minimum cut is proper** (`min-proper`), pp. 290-291. The original says that this is easy to show;
the translation adds the reason, that the weights are positive, which the proof here uses. -/
theorem IsMinCut.isProperCut [Finite E] (hG : G.Connected) (hw : G.Positive) (hX : G.IsMinCut X) :
    G.IsProperCut X := by
  refine (isProperCut_iff_reachable hX.1 hX.2.1).2 ⟨fun x hx y hy => hX.reachable hG hw hx hy,
    fun x hx y hy => ?_⟩
  have := hX.compl.reachable hG hw hx hy
  rwa [cutEdges_compl] at this

end WeightedGraph

end Dinitz1976
