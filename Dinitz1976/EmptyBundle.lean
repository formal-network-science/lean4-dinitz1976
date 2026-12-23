module

public import Dinitz1976.Cycle.Shrink
public import Dinitz1976.Number

/-! # A bundle to which no vertex is attributed

The set `V(S)` of the vertices attributed to a bundle `S` can be empty: on a cycle, the bundle of all the
cuts of single vertices leaves no vertex. -/

@[expose] public section

namespace Dinitz1976

variable {n : ℕ} [NeZero n]

/-- On the cycle, the cut of a single vertex is a p-cut. -/
theorem isPCut_singleton_weightedCycle (hn : 2 ≤ n) {w : ℝ} (hw : 0 < w) (v : ZMod n) :
    (weightedCycle n w).IsPCut {v} := by
  have hcompl : ({v} : Set (ZMod n))ᶜ.Nonempty := by
    rw [Set.nonempty_compl]
    intro h
    have := congr_arg Set.ncard h
    rw [Set.ncard_singleton, Set.ncard_univ, Nat.card_zmod] at this
    omega
  refine ⟨⟨⟨v, rfl⟩, hcompl, fun Y hY hYc => ?_⟩, fun Y _ => not_transversal_singleton v Y⟩
  rw [weightedCycle_cutWeight, weightedCycle_cutWeight]
  refine mul_le_mul_of_nonneg_right ?_ hw.le
  have hsub : {u : ZMod n | Sym2.Crosses {v} s(u, u + 1)} ⊆ {v, v - 1} := by
    intro u hu
    rw [Set.mem_ofPred_eq, Sym2.crosses_mk, Set.mem_singleton_iff, Set.mem_singleton_iff] at hu
    by_cases huv : u = v
    · exact Or.inl huv
    · exact Or.inr (eq_sub_of_add_eq (by tauto))
  exact_mod_cast ((Set.ncard_le_ncard hsub (Set.toFinite _)).trans (ncard_pair_le v (v - 1))).trans
    (two_le_ncard_crosses hY hYc)

/-- **The set of the vertices attributed to a bundle can be empty** (`empty-bundle`), p. 294: it is, for a
bundle of the p-cuts of a cycle with three vertices or more. -/
theorem exists_isBundle_forall_not_attributed (hn : 3 ≤ n) {w : ℝ} (hw : 0 < w) :
    ∃ B, IsBundle (pSystem (weightedCycle n w)) B ∧ ∀ v, ¬ Attributed B v := by
  have h := isParallelSystem_pSystem (weightedCycle n w)
  have hsing : ∀ v : ZMod n, {v} ∈ pSystem (weightedCycle n w) :=
    isPCut_singleton_weightedCycle (by omega) hw
  have h0 : ({0} : Set (ZMod n))ᶜ ∈ pSystem (weightedCycle n w) := h.compl_mem _ (hsing 0)
  refine ⟨branches (pSystem (weightedCycle n w)) {0}ᶜ, Or.inl ⟨_, h0, rfl⟩, fun v hv => ?_⟩
  have hmem : {v} ∈ dart (pSystem (weightedCycle n w)) {0}ᶜ := by
    refine ⟨hsing v, ?_⟩
    by_cases hv0 : v = 0
    · exact Or.inl (by rw [hv0, compl_compl])
    · refine Or.inr ⟨fun u hu => ?_, fun hsub => ?_⟩
      · rw [Set.mem_singleton_iff.1 hu]
        exact hv0
      · have huniv : (Set.univ : Set (ZMod n)) = {0, v} := by
          refine Set.Subset.antisymm (fun u _ => ?_) (Set.subset_univ _)
          by_cases hu : u = 0
          · exact Or.inl hu
          · exact Or.inr (hsub hu)
        have h₁ := ncard_pair_le (0 : ZMod n) v
        rw [← huniv, Set.ncard_univ, Nat.card_zmod] at h₁
        omega
  obtain ⟨Y, hY, hvY⟩ := (h.isOrientation_dart h0).exists_tops h hmem
  exact hv Y (h.tops_dart h0 ▸ hY) (hvY rfl)

end Dinitz1976
