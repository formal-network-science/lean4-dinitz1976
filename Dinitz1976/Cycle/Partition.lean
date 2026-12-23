module

public import Dinitz1976.Internal

/-! # Section 4: cyclic partitions

The proof of the theorem on cycle considers the partitions of the vertices whose factor-graph is a
`ĉ`-cycle. Such a partition is given here by a map `f` onto the numbers less than `k + 3`, whose fibers
are the classes in their cyclic order. A minimum cut refines a partition of this kind that has a class
of two or more vertices, and repeating this leads to a partition into single vertices. -/

@[expose] public section

namespace Dinitz1976

universe u v

variable {N : Type u} {E : Type v} {H : WeightedGraph N E} {c : ℝ} {k : ℕ} {f : N → ℕ}

/-- The fibers of `f` are `k + 3` classes whose factor-graph is a `c`-cycle: the weight between
consecutive classes, and between the last and the first, is `c / 2`, and no edge joins two other
classes. -/
structure IsCyclicPartition (H : WeightedGraph N E) (c : ℝ) (k : ℕ) (f : N → ℕ) : Prop where
  lt : ∀ v, f v < k + 3
  nonempty : ∀ i < k + 3, (f ⁻¹' {i}).Nonempty
  succ : ∀ i, i + 1 < k + 3 → H.between (f ⁻¹' {i}) (f ⁻¹' {i + 1}) = c / 2
  wrap : H.between (f ⁻¹' {k + 2}) (f ⁻¹' {0}) = c / 2
  other : ∀ i j, i < j → j < k + 3 → j ≠ i + 1 → ¬ (i = 0 ∧ j = k + 2) →
    H.edgesBetween (f ⁻¹' {i}) (f ⁻¹' {j}) = ∅

theorem edgesBetween_eq_empty_iff {A B : Set N} :
    H.edgesBetween A B = ∅ ↔ ∀ e, ∀ a ∈ A, ∀ b ∈ B, H.ends e ≠ s(a, b) := by
  simp only [Set.eq_empty_iff_forall_notMem, WeightedGraph.edgesBetween, Set.mem_ofPred_eq, not_exists,
    not_and, ne_eq]

theorem edgesBetween_eq_empty_of_subset {A A' B B' : Set N} (h : H.edgesBetween A' B' = ∅)
    (hA : A ⊆ A') (hB : B ⊆ B') : H.edgesBetween A B = ∅ :=
  Set.subset_empty_iff.1 (h ▸ WeightedGraph.edgesBetween_mono hA hB)

namespace IsCyclicPartition

/-- The classes, each moved one place on the cycle. -/
theorem rotate (h : IsCyclicPartition H c k f) :
    IsCyclicPartition H c k (fun v => if f v = k + 2 then 0 else f v + 1) := by
  set g : N → ℕ := fun v => if f v = k + 2 then 0 else f v + 1 with hg
  have h0 : g ⁻¹' {0} = f ⁻¹' {k + 2} := by
    ext v
    simp only [hg, Set.mem_preimage, Set.mem_singleton_iff]
    split_ifs with h' <;> simp [h']
  have hs : ∀ i, i < k + 2 → g ⁻¹' {i + 1} = f ⁻¹' {i} := by
    intro i hi
    ext v
    simp only [hg, Set.mem_preimage, Set.mem_singleton_iff]
    split_ifs with h' <;> constructor <;> intro h'' <;> first | omega | exact h''.elim
  refine ⟨fun v => ?_, fun i hi => ?_, fun i hi => ?_, ?_, fun i j hij hj hne hne' => ?_⟩
  · have := h.lt v
    simp only [hg]
    split_ifs <;> omega
  · rcases i with _ | i
    · rw [h0]
      exact h.nonempty _ (by omega)
    · rw [hs i (by omega)]
      exact h.nonempty _ (by omega)
  · rcases i with _ | i
    · rw [h0, hs 0 (by omega)]
      exact h.wrap
    · rw [hs i (by omega), hs (i + 1) (by omega)]
      exact h.succ i (by omega)
  · rw [h0, hs (k + 1) (by omega)]
    exact h.succ (k + 1) (by omega)
  · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [hs j (by omega)]
    rcases i with _ | i
    · rw [h0, WeightedGraph.edgesBetween_comm]
      exact h.other j (k + 2) (by omega) (by omega) (by omega) (by omega)
    · rw [hs i (by omega)]
      exact h.other i j (by omega) (by omega) (by omega) (by omega)

/-- The classes in the opposite order, the last one staying the last. -/
theorem reflect (h : IsCyclicPartition H c k f) :
    IsCyclicPartition H c k (fun v => if f v = k + 2 then k + 2 else k + 1 - f v) := by
  set g : N → ℕ := fun v => if f v = k + 2 then k + 2 else k + 1 - f v with hg
  have hl : g ⁻¹' {k + 2} = f ⁻¹' {k + 2} := by
    ext v
    simp only [hg, Set.mem_preimage, Set.mem_singleton_iff]
    split_ifs with h' <;> omega
  have hs : ∀ i, i < k + 2 → g ⁻¹' {i} = f ⁻¹' {k + 1 - i} := by
    intro i hi
    ext v
    have := h.lt v
    simp only [hg, Set.mem_preimage, Set.mem_singleton_iff]
    split_ifs with h' <;> omega
  refine ⟨fun v => ?_, fun i hi => ?_, fun i hi => ?_, ?_, fun i j hij hj hne hne' => ?_⟩
  · have := h.lt v
    simp only [hg]
    split_ifs <;> omega
  · by_cases hi' : i = k + 2
    · rw [hi', hl]
      exact h.nonempty _ (by omega)
    · rw [hs i (by omega)]
      exact h.nonempty _ (by omega)
  · rw [hs i (by omega), WeightedGraph.between_comm]
    by_cases hi' : i = k + 1
    · subst hi'
      rw [hl, Nat.sub_self]
      exact h.wrap
    · rw [hs (i + 1) (by omega)]
      have := h.succ (k + 1 - (i + 1)) (by omega)
      rwa [show k + 1 - (i + 1) + 1 = k + 1 - i by omega] at this
  · rw [hl, hs 0 (by omega), WeightedGraph.between_comm]
    exact h.succ (k + 1) (by omega)
  · rw [hs i (by omega)]
    by_cases hj' : j = k + 2
    · subst hj'
      rw [hl]
      exact h.other _ _ (by omega) (by omega) (by omega) (by omega)
    · rw [hs j (by omega), WeightedGraph.edgesBetween_comm]
      exact h.other _ _ (by omega) (by omega) (by omega) (by omega)

/-- Any class can be made the last one. -/
theorem exists_last (h : IsCyclicPartition H c k f) {i : ℕ} (hi : i < k + 3) :
    ∃ g, IsCyclicPartition H c k g ∧ g ⁻¹' {k + 2} = f ⁻¹' {i} := by
  obtain ⟨d, hd⟩ : ∃ d, i + d = k + 2 := ⟨k + 2 - i, by omega⟩
  induction d generalizing i f with
  | zero => exact ⟨f, h, by rw [show i = k + 2 by omega]⟩
  | succ d ih =>
    obtain ⟨g, hg, he⟩ := ih h.rotate (i := i + 1) (by omega) (by omega)
    refine ⟨g, hg, he.trans ?_⟩
    ext v
    have := h.lt v
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    split_ifs with h' <;> constructor <;> intro h'' <;> first | omega | exact h''.elim

/-- Outside of the last class, its vertices are joined only with the two neighboring classes. -/
theorem eq_of_ends (h : IsCyclicPartition H c k f) {e : E} {a b : N} (he : H.ends e = s(a, b))
    (ha : f a = k + 2) (hb : f b ≠ k + 2) : f b = k + 1 ∨ f b = 0 := by
  by_contra hcon
  have := h.lt b
  have hempty := h.other (f b) (k + 2) (by omega) (by omega) (by omega) (by omega)
  exact edgesBetween_eq_empty_iff.1 hempty e b rfl a ha (he.trans Sym2.eq_swap)

variable [Finite E]

/-- The weight of the cut that separates the last class from the others is `c`. -/
theorem cutWeight_last (h : IsCyclicPartition H c k f) (hw : H.Positive) :
    H.cutWeight (f ⁻¹' {k + 2}) = c := by
  set A := f ⁻¹' {k + 2}
  have hcompl : Aᶜ = f ⁻¹' {k + 1} ∪ (f ⁻¹' {0} ∪ {v | f v ≠ k + 2 ∧ f v ≠ k + 1 ∧ f v ≠ 0}) := by
    ext v
    simp only [A, Set.mem_compl_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union,
      Set.mem_ofPred_eq]
    omega
  have hrest : H.between A {v | f v ≠ k + 2 ∧ f v ≠ k + 1 ∧ f v ≠ 0} = 0 := by
    rw [WeightedGraph.between_eq_zero_iff hw, edgesBetween_eq_empty_iff]
    rintro e a ha b ⟨hb, hb', hb''⟩ he
    rcases h.eq_of_ends he ha hb with h' | h'
    · exact hb' h'
    · exact hb'' h'
  rw [WeightedGraph.cutWeight_eq_add hcompl, WeightedGraph.between_union_right, hrest, h.wrap,
    WeightedGraph.between_comm, h.succ (k + 1) (by omega)]
  · ring
  · rw [Set.disjoint_left]
    rintro v hv ⟨-, -, hv'⟩
    exact hv' hv
  · rw [Set.disjoint_left]
    rintro v (hv : f v = k + 2) (hv' : f v = 0)
    omega
  · rw [Set.disjoint_left]
    rintro v (hv : f v = k + 1) (hv' | ⟨-, hv', -⟩)
    · rw [Set.mem_preimage, Set.mem_singleton_iff] at hv'
      omega
    · exact hv' hv

variable [Finite N]

theorem isMinCut (h : IsCyclicPartition H H.minWeight k f) (hw : H.Positive) {i : ℕ}
    (hi : i < k + 3) : H.IsMinCut (f ⁻¹' {i}) := by
  refine WeightedGraph.isMinCut_iff.2 ⟨h.nonempty i hi, ?_, ?_⟩
  · obtain ⟨v, hv⟩ := h.nonempty (if i = 0 then 1 else 0) (by split_ifs <;> omega)
    refine ⟨v, fun hv' => ?_⟩
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hv hv'
    split_ifs at hv <;> omega
  · obtain ⟨g, hg, he⟩ := h.exists_last hi
    rw [← he, hg.cutWeight_last hw]

end IsCyclicPartition

/-- The four sets into which two transversal cuts part the vertices, in the form of the lemma on a
quadrangle. -/
theorem quadrangle_of_transversal [Finite E] (hw : H.Positive) {X Y : Set N} (hX : H.IsMinCut X)
    (hY : H.IsMinCut Y) (hXY : Transversal X Y) :
    (H.between (X ∩ Y) (Xᶜ ∩ Yᶜ) = 0 ∧ H.between (X ∩ Yᶜ) (Xᶜ ∩ Y) = 0 ∧
      H.between (X ∩ Y) (X ∩ Yᶜ) = H.minWeight / 2 ∧ H.between (X ∩ Yᶜ) (Xᶜ ∩ Yᶜ) = H.minWeight / 2 ∧
      H.between (Xᶜ ∩ Yᶜ) (Xᶜ ∩ Y) = H.minWeight / 2 ∧ H.between (Xᶜ ∩ Y) (X ∩ Y) = H.minWeight / 2) ∧
    (H.IsMinCut (X ∩ Y) ∧ H.IsMinCut (X ∩ Yᶜ) ∧ H.IsMinCut (Xᶜ ∩ Yᶜ) ∧ H.IsMinCut (Xᶜ ∩ Y)) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hXY
  refine quadrangle hw h₁ h₂ h₄ h₃ ?_ ?_ ?_ ?_
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true]
    simp only [Set.disjoint_left, Set.mem_inter_iff, Set.mem_compl_iff]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> intro z <;> tauto
  · ext z
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_univ, iff_true]
    tauto
  · rwa [Set.inter_union_compl]
  · rwa [Set.inter_comm X Y, Set.inter_comm Xᶜ Y, Set.inter_union_compl]

namespace IsCyclicPartition

variable [Finite E]

/-- **A minimum cut that parts the last class and not the class before it** refines the partition: it
replaces the last class `A` by the part `A₁` on the side of the class before it and the part `A₂`. -/
theorem split (h : IsCyclicPartition H H.minWeight k f) (hw : H.Positive) {R : Set N}
    (hA : H.IsMinCut (f ⁻¹' {k + 2})) (hR : H.IsMinCut R) (hAR : Transversal (f ⁻¹' {k + 2}) R)
    (hB : f ⁻¹' {k + 1} ⊆ R) :
    ∃ g, IsCyclicPartition H H.minWeight (k + 1) g := by
  classical
  obtain ⟨⟨-, h₂₁, q₁₂, -, -, -⟩, -, m₂, -, -⟩ := quadrangle_of_transversal hw hA hR hAR
  set A := f ⁻¹' {k + 2} with hAdef
  have hAn : ∀ {v}, v ∈ A ↔ f v = k + 2 := Iff.rfl
  have hBA : ∀ v, f v = k + 1 → v ∈ Aᶜ ∩ R := fun v hv => ⟨fun hv' => by
    rw [hAn] at hv'
    omega, hB hv⟩
  have e₂₁ := (WeightedGraph.between_eq_zero_iff hw).1 h₂₁
  -- The class before `A` is not joined to `A₂`, so that it has the weight `ĉ / 2` to `A₁`.
  have eB : H.edgesBetween (f ⁻¹' {k + 1}) (A ∩ Rᶜ) = ∅ := by
    rw [WeightedGraph.edgesBetween_comm]
    exact edgesBetween_eq_empty_of_subset e₂₁ subset_rfl hBA
  have dA : Disjoint (A ∩ R) (A ∩ Rᶜ) := by
    rw [Set.disjoint_left]
    exact fun v hv hv' => hv'.2 hv.2
  have dBA : Disjoint (f ⁻¹' {k + 1}) A := by
    rw [Set.disjoint_left]
    exact fun v hv hv' => (hBA v hv).1 hv'
  have dCA : Disjoint A (f ⁻¹' {0}) := by
    rw [Set.disjoint_left]
    rintro v (hv : f v = k + 2) (hv' : f v = 0)
    omega
  have wB : H.between (f ⁻¹' {k + 1}) (A ∩ R) = H.minWeight / 2 := by
    have := h.succ (k + 1) (by omega)
    rw [← hAdef, ← Set.inter_union_compl A R, WeightedGraph.between_union_right dA
      (dBA.mono_right Set.inter_subset_left), (WeightedGraph.between_eq_zero_iff hw).2 eB, add_zero] at this
    exact this
  -- `A` is joined only to the class before it and the class `C` after it, so that `c(A₂, A₂ᶜ) = ĉ`,
  -- `c(A₂, A₁) = ĉ / 2` and `c(A₂, B) = 0` give `c(A₂, C) = ĉ / 2`.
  have wC : H.between (A ∩ Rᶜ) (f ⁻¹' {0}) = H.minWeight / 2 := by
    set D : Set N := {v | f v ≠ k + 2 ∧ f v ≠ k + 1 ∧ f v ≠ 0} with hD
    have eB' : H.between (A ∩ Rᶜ) (f ⁻¹' {k + 1}) = 0 := by
      rw [WeightedGraph.between_comm, WeightedGraph.between_eq_zero_iff hw]
      exact eB
    have eD : H.between (A ∩ Rᶜ) D = 0 := by
      rw [WeightedGraph.between_eq_zero_iff hw, edgesBetween_eq_empty_iff]
      rintro e a ha b ⟨hb, hb', hb''⟩ he
      rcases h.eq_of_ends he ha.1 hb with h' | h'
      · exact hb' h'
      · exact hb'' h'
    have hcompl : (A ∩ Rᶜ)ᶜ = (A ∩ R) ∪ (f ⁻¹' {k + 1} ∪ (f ⁻¹' {0} ∪ D)) := by
      ext v
      simp only [hD, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_union, hAn, Set.mem_preimage,
        Set.mem_singleton_iff, Set.mem_ofPred_eq]
      by_cases hv : v ∈ R <;> by_cases h₂ : f v = k + 2 <;> by_cases h₁ : f v = k + 1 <;>
        by_cases h₀ : f v = 0 <;> simp [hv, h₀, h₁, h₂]
    have dBCD : Disjoint (f ⁻¹' {k + 1}) (f ⁻¹' {0} ∪ D) := by
      rw [Set.disjoint_left]
      rintro v (hv : f v = k + 1) (hv' | ⟨-, hv', -⟩)
      · rw [Set.mem_preimage, Set.mem_singleton_iff] at hv'
        omega
      · exact hv' hv
    have dCD : Disjoint (f ⁻¹' {0}) D := by
      rw [Set.disjoint_left]
      exact fun v hv hv' => hv'.2.2 hv
    have dAD : Disjoint A D := by
      rw [Set.disjoint_left]
      exact fun v hv hv' => hv'.1 hv
    have dA' : Disjoint A (f ⁻¹' {k + 1} ∪ (f ⁻¹' {0} ∪ D)) := by
      simp only [Set.disjoint_union_right]
      exact ⟨dBA.symm, dCA, dAD⟩
    have hc := m₂.cutWeight_eq
    rw [WeightedGraph.cutWeight_eq_add hcompl (dA'.mono_left Set.inter_subset_left),
      WeightedGraph.between_union_right dBCD (dBA.symm.mono_left Set.inter_subset_left),
      WeightedGraph.between_union_right dCD (dCA.mono_left Set.inter_subset_left), eB', eD,
      WeightedGraph.between_comm _ (A ∩ R), q₁₂] at hc
    linarith
  have eC : H.edgesBetween (f ⁻¹' {0}) (A ∩ R) = ∅ := by
    rw [← WeightedGraph.between_eq_zero_iff hw, WeightedGraph.between_comm]
    have := h.wrap
    rw [← hAdef, ← Set.inter_union_compl A R, WeightedGraph.between_union_left dA
      (by exact dCA.mono_left Set.inter_subset_left), wC] at this
    linarith
  set g : N → ℕ := fun v => if f v = k + 2 ∧ v ∉ R then k + 3 else f v with hg
  have hs : ∀ i, i < k + 2 → g ⁻¹' {i} = f ⁻¹' {i} := by
    intro i hi
    ext v
    simp only [hg, Set.mem_preimage, Set.mem_singleton_iff]
    split_ifs with h' <;> omega
  have hs₁ : g ⁻¹' {k + 2} = A ∩ R := by
    ext v
    simp only [hg, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, hAn]
    split_ifs with h'
    · exact ⟨fun h => by omega, fun h => absurd h.2 h'.2⟩
    · exact ⟨fun h => ⟨h, by_contra fun hR => h' ⟨h, hR⟩⟩, fun h => h.1⟩
  have hs₂ : g ⁻¹' {k + 3} = A ∩ Rᶜ := by
    ext v
    have := h.lt v
    simp only [hg, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, hAn, Set.mem_compl_iff]
    split_ifs with h'
    · simpa using h'
    · exact ⟨fun h => by omega, fun h => absurd h h'⟩
  refine ⟨g, fun v => ?_, fun i hi => ?_, fun i hi => ?_, ?_, fun i j hij hj hne hne' => ?_⟩
  · have := h.lt v
    simp only [hg]
    split_ifs <;> omega
  · rcases Nat.lt_or_ge i (k + 2) with hi' | hi'
    · rw [hs i hi']
      exact h.nonempty i (by omega)
    · obtain rfl | rfl : i = k + 2 ∨ i = k + 3 := by omega
      · rw [hs₁]
        exact hAR.1
      · rw [hs₂]
        exact hAR.2.1
  · rcases Nat.lt_or_ge (i + 1) (k + 2) with hi' | hi'
    · rw [hs i (by omega), hs (i + 1) hi']
      exact h.succ i (by omega)
    · obtain rfl | rfl : i = k + 1 ∨ i = k + 2 := by omega
      · rw [hs (k + 1) (by omega), hs₁]
        exact wB
      · rw [hs₁, hs₂]
        exact q₁₂
  · rw [show k + 1 + 2 = k + 3 by omega, hs₂, hs 0 (by omega)]
    exact wC
  · rcases Nat.lt_or_ge j (k + 2) with hj' | hj'
    · rw [hs i (by omega), hs j hj']
      exact h.other i j hij (by omega) hne (by omega)
    · obtain rfl | rfl : j = k + 2 ∨ j = k + 3 := by omega
      · rw [hs i (by omega), hs₁]
        by_cases hi0 : i = 0
        · subst hi0
          exact eC
        · exact edgesBetween_eq_empty_of_subset (h.other i (k + 2) hij (by omega) hne (by omega))
            subset_rfl Set.inter_subset_left
      · rw [hs i (by omega), hs₂]
        by_cases hi1 : i = k + 1
        · subst hi1
          exact eB
        · exact edgesBetween_eq_empty_of_subset
            (h.other i (k + 2) (by omega) (by omega) (by omega) (by omega))
            subset_rfl Set.inter_subset_left

/-- **A minimum cut parts at most two classes** (p. 300). The weight between the two parts of a class that a
minimum cut `R` parts is `ĉ / 2`, and `c(R) = ĉ`: `R` does not part three disjoint sets in this way. -/
theorem not_parts_three (hw : H.Positive) (hpos : 0 < H.minWeight) {R A B C : Set N}
    (hR : H.IsMinCut R) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (wA : H.between (A ∩ R) (A ∩ Rᶜ) = H.minWeight / 2)
    (wB : H.between (B ∩ R) (B ∩ Rᶜ) = H.minWeight / 2)
    (wC : H.between (C ∩ R) (C ∩ Rᶜ) = H.minWeight / 2) : False := by
  have hd : ∀ {S T : Set N}, Disjoint S T → Disjoint (S ∩ R) (T ∩ R) := fun h =>
    h.mono Set.inter_subset_left Set.inter_subset_left
  have hdc : ∀ S : Set N, Disjoint (S ∩ R) Rᶜ := fun S =>
    disjoint_compl_right.mono_left Set.inter_subset_right
  have hle : H.between ((A ∩ R) ∪ ((B ∩ R) ∪ (C ∩ R))) Rᶜ ≤ H.between R Rᶜ :=
    WeightedGraph.between_mono hw (Set.union_subset Set.inter_subset_right
      (Set.union_subset Set.inter_subset_right Set.inter_subset_right)) subset_rfl disjoint_compl_right
  have hm := hR.cutWeight_eq
  rw [WeightedGraph.cutWeight] at hm
  rw [WeightedGraph.between_union_left (by simp [hd hAB, hd hAC]) (hdc A),
    WeightedGraph.between_union_left (hd hBC) (hdc B), hm] at hle
  have key : ∀ S : Set N, H.between (S ∩ R) (S ∩ Rᶜ) ≤ H.between (S ∩ R) Rᶜ := fun S =>
    WeightedGraph.between_mono hw subset_rfl Set.inter_subset_right (hdc S)
  have := key A
  have := key B
  have := key C
  linarith

/-- **A cyclic partition with a class of two or more vertices has a refinement with one more class**, when
every p-cut separates a single vertex. The cut `R_A` of the class `A` is then a t-cut, and is transversal
to a minimum cut `R`. Since `R` parts at most two classes, it does not part one of the two classes that
neighbor `A`. -/
theorem exists_refinement [Finite N] (h : IsCyclicPartition H H.minWeight k f) (hw : H.Positive)
    (hpos : 0 < H.minWeight) (hp : ∀ P, H.IsPCut P → P.Subsingleton ∨ Pᶜ.Subsingleton) {i : ℕ}
    (hi : i < k + 3) (hcard : ¬ (f ⁻¹' {i}).Subsingleton) :
    ∃ g, IsCyclicPartition H H.minWeight (k + 1) g := by
  obtain ⟨f', h', he⟩ := h.exists_last hi
  rw [← he] at hcard
  clear he h
  rename' f' => f₁, h' => h
  have hA := h.isMinCut hw (i := k + 2) (by omega)
  obtain ⟨-, R, hR, hAR⟩ : H.IsTCut (f₁ ⁻¹' {k + 2}) := by
    refine hA.isPCut_or_isTCut.resolve_left fun hpc => ?_
    rcases hp _ hpc with hs | hs
    · exact hcard hs
    · obtain ⟨a, ha⟩ := h.nonempty 0 (by omega)
      obtain ⟨b, hb⟩ := h.nonempty 1 (by omega)
      rw [Set.mem_preimage, Set.mem_singleton_iff] at ha hb
      have := hs (x := a) (by simp [ha]) (y := b) (by simp [hb])
      rw [this, hb] at ha
      omega
  have hR' := hR.compl
  have hAR' := transversal_compl_right.2 hAR
  have hB := h.isMinCut hw (i := k + 1) (by omega)
  have hC := h.isMinCut hw (i := 0) (by omega)
  have h' := h.reflect
  set f₂ : N → ℕ := fun v => if f₁ v = k + 2 then k + 2 else k + 1 - f₁ v with hf₂
  have hA₂ : f₂ ⁻¹' {k + 2} = f₁ ⁻¹' {k + 2} := by
    ext v
    simp only [hf₂, Set.mem_preimage, Set.mem_singleton_iff]
    split_ifs with h' <;> omega
  have hB₂ : f₂ ⁻¹' {k + 1} = f₁ ⁻¹' {0} := by
    ext v
    have := h.lt v
    simp only [hf₂, Set.mem_preimage, Set.mem_singleton_iff]
    split_ifs with h' <;> omega
  by_cases h₁ : f₁ ⁻¹' {k + 1} ⊆ R
  · exact h.split hw hA hR hAR h₁
  by_cases h₂ : f₁ ⁻¹' {k + 1} ⊆ Rᶜ
  · exact h.split hw hA hR' hAR' h₂
  by_cases h₃ : f₁ ⁻¹' {0} ⊆ R
  · exact h'.split hw (hA₂ ▸ hA) hR (hA₂ ▸ hAR) (hB₂ ▸ h₃)
  by_cases h₄ : f₁ ⁻¹' {0} ⊆ Rᶜ
  · exact h'.split hw (hA₂ ▸ hA) hR' (hA₂ ▸ hAR') (hB₂ ▸ h₄)
  -- `R` would part the three classes, each into parts between which there is the weight `ĉ / 2`.
  exfalso
  have q := (quadrangle_of_transversal hw hA hR hAR).1.2.2.1
  obtain ⟨⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩, -, -⟩ := hAR
  have part : ∀ i, i < k + 2 → ¬ f₁ ⁻¹' {i} ⊆ R → ¬ f₁ ⁻¹' {i} ⊆ Rᶜ → H.IsMinCut (f₁ ⁻¹' {i}) →
      H.between (f₁ ⁻¹' {i} ∩ R) (f₁ ⁻¹' {i} ∩ Rᶜ) = H.minWeight / 2 := by
    intro i hi hn hn' hm
    obtain ⟨x, hx, hxR⟩ := Set.not_subset.1 hn
    obtain ⟨y, hy, hyR⟩ := Set.not_subset.1 hn'
    have hout : ∀ a, f₁ a = k + 2 → a ∈ (f₁ ⁻¹' {i})ᶜ := fun a ha ha' => by
      rw [Set.mem_preimage, Set.mem_singleton_iff] at ha'
      omega
    have ht : Transversal (f₁ ⁻¹' {i}) R := ⟨⟨y, hy, not_not.1 hyR⟩, ⟨x, hx, hxR⟩,
      ⟨a₁, hout a₁ ha₁.1, ha₁.2⟩, ⟨a₂, hout a₂ ha₂.1, ha₂.2⟩⟩
    exact (quadrangle_of_transversal hw hm hR ht).1.2.2.1
  have hd : ∀ i j, i ≠ j → Disjoint (f₁ ⁻¹' {i}) (f₁ ⁻¹' {j}) := by
    intro i j hij
    rw [Set.disjoint_left]
    exact fun v hv hv' => hij (hv.symm.trans hv')
  exact not_parts_three hw hpos hR (hd _ _ (by omega)) (hd _ _ (by omega)) (hd _ _ (by omega)) q
    (part (k + 1) (by omega) h₁ h₂ hB) (part 0 (by omega) h₃ h₄ hC)

/-- **The partition into single vertices.** Refining a cyclic partition as long as a class has two or more
vertices leads to one whose classes are single vertices. -/
theorem exists_injective [Finite N] (h : IsCyclicPartition H H.minWeight k f) (hw : H.Positive)
    (hpos : 0 < H.minWeight) (hp : ∀ P, H.IsPCut P → P.Subsingleton ∨ Pᶜ.Subsingleton) :
    ∃ k f, IsCyclicPartition H H.minWeight k f ∧ Function.Injective f := by
  have hcard : ∀ {k f}, IsCyclicPartition H H.minWeight k f → k + 3 ≤ Nat.card N := by
    intro k f h
    choose x hx using fun i : Fin (k + 3) => h.nonempty i i.2
    have hinj : Function.Injective x := fun i j hij => Fin.ext (by
      have hi : f (x i) = i := hx i
      have hj : f (x j) = j := hx j
      rw [← hi, ← hj, hij])
    simpa using Nat.card_le_card_of_injective x hinj
  obtain ⟨d, hd⟩ : ∃ d, k + 3 + d = Nat.card N := ⟨_, Nat.add_sub_of_le (hcard h)⟩
  induction d generalizing k f with
  | zero =>
    by_cases hall : ∀ i < k + 3, (f ⁻¹' {i}).Subsingleton
    · exact ⟨k, f, h, fun v w hvw => hall _ (h.lt v) rfl hvw.symm⟩
    · push Not at hall
      obtain ⟨i, hi, hi'⟩ := hall
      obtain ⟨g, hg⟩ := h.exists_refinement hw hpos hp hi (Set.not_subsingleton_iff.2 hi')
      have := hcard hg
      omega
  | succ d ih =>
    by_cases hall : ∀ i < k + 3, (f ⁻¹' {i}).Subsingleton
    · exact ⟨k, f, h, fun v w hvw => hall _ (h.lt v) rfl hvw.symm⟩
    · push Not at hall
      obtain ⟨i, hi, hi'⟩ := hall
      obtain ⟨g, hg⟩ := h.exists_refinement hw hpos hp hi (Set.not_subsingleton_iff.2 hi')
      exact ih hg (by omega)

end IsCyclicPartition

/-- The four classes into which two transversal minimum cuts part the vertices are a cyclic partition. -/
theorem exists_isCyclicPartition [Finite E] (hw : H.Positive) {P Q : Set N} (hP : H.IsMinCut P)
    (hQ : H.IsMinCut Q) (hPQ : Transversal P Q) : ∃ f, IsCyclicPartition H H.minWeight 1 f := by
  classical
  obtain ⟨⟨h₁₃, h₂₄, h₁₂, h₂₃, h₃₄, h₄₁⟩, -⟩ := quadrangle_of_transversal hw hP hQ hPQ
  obtain ⟨n₁, n₂, n₄, n₃⟩ := hPQ
  set f : N → ℕ := fun v => if v ∈ P then (if v ∈ Q then 0 else 1) else (if v ∈ Q then 3 else 2) with hf
  have e₀ : f ⁻¹' {0} = P ∩ Q := by
    ext v
    by_cases h₁ : v ∈ P <;> by_cases h₂ : v ∈ Q <;> simp [hf, h₁, h₂]
  have e₁ : f ⁻¹' {1} = P ∩ Qᶜ := by
    ext v
    by_cases h₁ : v ∈ P <;> by_cases h₂ : v ∈ Q <;> simp [hf, h₁, h₂]
  have e₂ : f ⁻¹' {2} = Pᶜ ∩ Qᶜ := by
    ext v
    by_cases h₁ : v ∈ P <;> by_cases h₂ : v ∈ Q <;> simp [hf, h₁, h₂]
  have e₃ : f ⁻¹' {3} = Pᶜ ∩ Q := by
    ext v
    by_cases h₁ : v ∈ P <;> by_cases h₂ : v ∈ Q <;> simp [hf, h₁, h₂]
  refine ⟨f, fun v => ?_, fun i hi => ?_, fun i hi => ?_, ?_, fun i j hij hj hne hne' => ?_⟩
  · simp only [hf]
    split_ifs <;> omega
  · obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    · rwa [e₀]
    · rwa [e₁]
    · rwa [e₂]
    · rwa [e₃]
  · obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    · rw [e₀, zero_add, e₁, h₁₂]
    · rw [e₁, show 1 + 1 = 2 from rfl, e₂, h₂₃]
    · rw [e₂, show 2 + 1 = 3 from rfl, e₃, h₃₄]
  · rw [show 1 + 2 = 3 from rfl, e₃, e₀, h₄₁]
  · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) := by omega
    · rw [e₀, e₂]
      exact (WeightedGraph.between_eq_zero_iff hw).1 h₁₃
    · rw [e₁, e₃]
      exact (WeightedGraph.between_eq_zero_iff hw).1 h₂₄

end Dinitz1976
