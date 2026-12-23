module

public import Dinitz1976.Cycle.Partition
public import Dinitz1976.Cycle.Shrink
public import Dinitz1976.Cycle.Weights

/-! # Section 4: the theorem on cycle -/

@[expose] public section

namespace Dinitz1976

universe u v

variable {V : Type u} {E : Type v}

/-- The graph `H` is a `c`-cycle: its vertices can be placed on a cycle so that the edges between two
consecutive vertices have the total weight `c / 2`, and no weight joins two other vertices. -/
def IsCCycle (H : WeightedGraph V E) (c : ℝ) : Prop :=
  ∃ (m : ℕ) (x : Fin m ≃ V), 3 ≤ m ∧ ∀ i j, i ≠ j →
    ((SimpleGraph.cycleGraph m).Adj i j → H.between {x i} {x j} = c / 2) ∧
    (¬ (SimpleGraph.cycleGraph m).Adj i j → H.between {x i} {x j} = 0)

/-- A cyclic partition into single vertices makes the graph a `c`-cycle. -/
theorem IsCyclicPartition.isCCycle {H : WeightedGraph V E} {c : ℝ} {k : ℕ} {f : V → ℕ} [Finite E]
    (h : IsCyclicPartition H c k f) (hw : H.Positive) (hf : Function.Injective f) : IsCCycle H c := by
  have hbij : Function.Bijective fun v => (⟨f v, h.lt v⟩ : Fin (k + 3)) := by
    refine ⟨fun v w hvw => hf (Fin.ext_iff.1 hvw), fun i => ?_⟩
    obtain ⟨v, hv⟩ := h.nonempty i i.2
    exact ⟨v, Fin.ext hv⟩
  let x : Fin (k + 3) ≃ V := (Equiv.ofBijective _ hbij).symm
  have hx : ∀ i : Fin (k + 3), f (x i) = i := fun i =>
    Fin.ext_iff.1 ((Equiv.ofBijective _ hbij).apply_symm_apply i)
  have hfib : ∀ i : Fin (k + 3), ({x i} : Set V) = f ⁻¹' {(i : ℕ)} := by
    intro i
    ext v
    rw [Set.mem_singleton_iff, Set.mem_preimage, Set.mem_singleton_iff, ← hx i]
    exact hf.eq_iff.symm
  -- The case `i < j`; the other one is symmetric.
  have key : ∀ i j : Fin (k + 3), i < j →
      ((SimpleGraph.cycleGraph (k + 3)).Adj i j → H.between {x i} {x j} = c / 2) ∧
      (¬ (SimpleGraph.cycleGraph (k + 3)).Adj i j → H.between {x i} {x j} = 0) := by
    intro i j hij
    have hadj : (SimpleGraph.cycleGraph (k + 3)).Adj i j ↔
        (j : ℕ) = i + 1 ∨ ((i : ℕ) = 0 ∧ (j : ℕ) = k + 2) := by
      rw [SimpleGraph.cycleGraph_adj, sub_eq_iff_eq_add, sub_eq_iff_eq_add, add_comm 1 j, add_comm 1 i]
      simp only [Fin.ext_iff, Fin.val_add_one, Fin.val_last]
      have := j.isLt
      rw [Fin.lt_def] at hij
      split_ifs <;> omega
    rw [hadj, hfib, hfib]
    constructor
    · rintro (hj | ⟨hi, hj⟩)
      · rw [hj]
        exact h.succ i (hj ▸ j.isLt)
      · rw [hi, hj, WeightedGraph.between_comm]
        exact h.wrap
    · intro hn
      rw [not_or] at hn
      exact (WeightedGraph.between_eq_zero_iff hw).2 (h.other i j hij j.isLt hn.1 hn.2)
  refine ⟨k + 3, x, by omega, fun i j hij => ?_⟩
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact key i j hlt
  · rw [SimpleGraph.adj_comm, WeightedGraph.between_comm]
    exact key j i hlt

/-- **The theorem on cycle for a graph whose p-cuts separate single vertices.** When it has a t-cut, it is
a `ĉ`-cycle, and each of its vertices is separated from the others by a p-cut. -/
theorem isCCycle_of_isTCut [Finite V] [Finite E] {H : WeightedGraph V E} (hw : H.Positive)
    (hpos : 0 < H.minWeight) (hp : ∀ P, H.IsPCut P → P.Subsingleton ∨ Pᶜ.Subsingleton)
    {P : Set V} (hP : H.IsTCut P) : IsCCycle H H.minWeight ∧ ∀ v, H.IsPCut {v} := by
  obtain ⟨hPm, Q, hQ, hPQ⟩ := hP
  obtain ⟨f₀, h₀⟩ := exists_isCyclicPartition hw hPm hQ hPQ
  obtain ⟨k, f, h, hf⟩ := h₀.exists_injective hw hpos hp
  refine ⟨h.isCCycle hw hf, fun v => ⟨?_, fun Y _ => not_transversal_singleton v Y⟩⟩
  have : ({v} : Set V) = f ⁻¹' {f v} := by
    ext w
    exact hf.eq_iff.symm
  rw [this]
  exact h.isMinCut hw (h.lt v)

variable [Finite V] [Finite E] {G : WeightedGraph V E} {B : Set (Set V)}

/-- A bundle with an internal t-cut is not empty. -/
theorem WeightedGraph.IsInternal.nonempty (hw : G.Positive) (hB : IsBundle (pSystem G) B)
    {Z : Set V} (hZ : G.IsInternal B Z) : B.Nonempty := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, -⟩ := hZ.1.1
  obtain ⟨X, hX, -⟩ := exists_pCut_of_isMinCut hw hZ.1.1 ha hb
  rcases hB with ⟨Y, -, rfl⟩ | ⟨hemp, -⟩
  · exact ⟨Yᶜ, Or.inl rfl⟩
  · exact absurd (hemp ▸ hX : X ∈ (∅ : Set (Set V))) (Set.notMem_empty X)

/-- **Theorem on cycle** (`cycle`), p. 5. When a bundle has an internal t-cut, the graph `G_S` is a
`ĉ`-cycle on the vertices `x_R` of the cuts of the bundle. -/
theorem cycle_theorem (hG : G.Connected) (hw : G.Positive) (hB : IsBundle (pSystem G) B) {Z : Set V}
    (hZ : G.IsInternal B Z) :
    IsCCycle (shrunkGraph G B) G.minWeight ∧ ∀ x : ShrunkVertex B, x.1 ∈ B := by
  have hne := hZ.nonempty hw hB
  have hw' : (shrunkGraph G B).Positive := hw
  have hp := shrunkGraph_isPCut_iff hB hne
  have hpos : 0 < (shrunkGraph G B).minWeight := by
    rw [shrunkGraph_minWeight hB hne, ← hZ.1.1.cutWeight_eq]
    exact hG.cutWeight_pos hw hZ.1.1.1 hZ.1.1.2.1
  obtain ⟨P, rfl, -⟩ := (shrunkGraph_isTCut_iff hB hne).2 Z hZ
  have hP := ((shrunkGraph_isTCut_iff hB hne).1 P).2 hZ
  obtain ⟨h₁, h₂⟩ := isCCycle_of_isTCut hw' hpos (fun Q hQ => by
    obtain ⟨x, -, rfl | rfl⟩ := (hp Q).1 hQ
    · exact Or.inl Set.subsingleton_singleton
    · exact Or.inr (by rw [compl_compl]; exact Set.subsingleton_singleton)) hP
  rw [shrunkGraph_minWeight hB hne] at h₁
  refine ⟨h₁, fun v => ?_⟩
  obtain ⟨x, hx, he | he⟩ := (hp {v}).1 (h₂ v)
  · rwa [Set.singleton_eq_singleton_iff.1 he]
  · -- A cycle has at least three vertices.
    exfalso
    obtain ⟨m, e, hm, -⟩ := h₁
    have hcard : Nat.card (ShrunkVertex B) = m := by rw [← Nat.card_congr e, Nat.card_fin]
    have huniv : (Set.univ : Set (ShrunkVertex B)) ⊆ {v, x} := fun y _ => by
      by_cases hy : y = x
      · exact Or.inr hy
      · exact Or.inl (he ▸ hy : y ∈ ({v} : Set _))
    have h₃ := Set.ncard_le_ncard huniv (Set.toFinite _)
    have h₄ := Set.ncard_insert_le v {x}
    rw [Set.ncard_univ, hcard] at h₃
    rw [Set.ncard_singleton] at h₄
    omega

omit [Finite V] [Finite E] in
/-- A `c`-cycle has the weights of the plant that consists of one cycle. -/
theorem IsCCycle.exists_sameWeights {H : WeightedGraph V E} {c : ℝ} (hH : IsCCycle H c) :
    ∃ (k : ℕ) (x : Fin (k + 3) ≃ V),
      WeightedGraph.SameWeights (cPlant (SimpleGraph.cycleGraph (k + 3)) c) H x := by
  obtain ⟨m, x, hm, hx⟩ := hH
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  refine ⟨k, x, fun i j hij => ?_⟩
  by_cases hadj : (SimpleGraph.cycleGraph (k + 3)).Adj i j
  · rw [(hx i j hij).1 hadj, (between_cPlant_cycleGraph c).1 hadj]
  · rw [(hx i j hij).2 hadj, (between_cPlant_cycleGraph c).2 hadj]

omit [Finite V] in
/-- A proper cut of a `c`-cycle has the weight `c`. -/
theorem IsCCycle.cutWeight_eq {H : WeightedGraph V E} (hw : H.Positive) {c : ℝ} (hc : 0 < c)
    (hH : IsCCycle H c) {P : Set V} (hP : H.IsProperCut P) : H.cutWeight P = c := by
  obtain ⟨k, x, hs⟩ := hH.exists_sameWeights
  obtain ⟨Q, rfl⟩ := x.surjective.image_surjective P
  rw [hs.cutWeight_eq]
  exact (isPlant_cycleGraph k).cutWeight_of_isProperCut
    ((hs.isProperCut_iff (cPlant_positive hc) hw).1 hP)

omit [Finite V] [Finite E] in
theorem shrunkGraph_connected (hG : G.Connected) : (shrunkGraph G B).Connected := by
  rw [WeightedGraph.connected_iff] at hG ⊢
  obtain ⟨⟨v⟩, hG⟩ := hG
  refine ⟨⟨Set.rangeFactorization (shrink B) v⟩, fun P hP hPc => ?_⟩
  have := hG _ (unshrink_nonempty.2 hP) (unshrink_nonempty.2 hPc)
  rwa [WeightedGraph.cutEdges, shrunkGraph, WeightedGraph.edgesBetween_mapVertices]

/-- **Remark on the t-cuts of `G_S`** (`cycle-remark`), p. 6. They are the cuts that separate the cycle
`G_S` into two connected parts with at least two vertices each. -/
theorem cycle_remark (hG : G.Connected) (hw : G.Positive) (hB : IsBundle (pSystem G) B) {Z : Set V}
    (hZ : G.IsInternal B Z) (P : Set (ShrunkVertex B)) :
    (shrunkGraph G B).IsTCut P ↔
      (shrunkGraph G B).IsProperCut P ∧ 2 ≤ P.ncard ∧ 2 ≤ Pᶜ.ncard := by
  have hne := hZ.nonempty hw hB
  have hw' : (shrunkGraph G B).Positive := hw
  have hG' := shrunkGraph_connected (B := B) hG
  constructor
  · rintro ⟨hP, Q, -, ⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩
    refine ⟨hP.isProperCut hG' hw', ?_, ?_⟩
    · exact (Set.one_lt_ncard (Set.toFinite _)).2 ⟨a, ha.1, b, hb.1, fun he => hb.2 (he ▸ ha.2)⟩
    · exact (Set.one_lt_ncard (Set.toFinite _)).2 ⟨c, hc.1, d, hd.1, fun he => hd.2 (he ▸ hc.2)⟩
  · rintro ⟨hP, h₁, h₂⟩
    have hpos : 0 < G.minWeight := by
      rw [← hZ.1.1.cutWeight_eq]
      exact hG.cutWeight_pos hw hZ.1.1.1 hZ.1.1.2.1
    obtain ⟨hPn, hPcn⟩ := hP.nonempty hG'
    have hPm : (shrunkGraph G B).IsMinCut P := by
      rw [WeightedGraph.isMinCut_iff, shrunkGraph_minWeight hB hne]
      exact ⟨hPn, hPcn, (cycle_theorem hG hw hB hZ).1.cutWeight_eq hw' hpos hP⟩
    refine hPm.isPCut_or_isTCut.resolve_left fun hPp => ?_
    obtain ⟨x, -, rfl | rfl⟩ := (shrunkGraph_isPCut_iff hB hne P).1 hPp
    · rw [Set.ncard_singleton] at h₁
      omega
    · rw [compl_compl, Set.ncard_singleton] at h₂
      omega

end Dinitz1976
