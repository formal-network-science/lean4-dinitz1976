module

public import Dinitz1976.Quadrangle

/-! # Section 2: the p-cuts of the path of three vertices

The path `0 - 1 - 2` with unit weights (`threePath`) has the minimum cuts of one edge, and no two of
its cuts are transversal, so that its system of p-cuts is `{{0}, {1, 2}, {0, 1}, {2}}`
(`pSystem_threePath`). On this graph, the rule of p. 294 of the original for the vertices of a
bundle, as printed, puts the vertex `1` in more than one bundle (`attributed_false`). -/

@[expose] public section

namespace Dinitz1976

theorem threePath_cutEdges_eq {X : Set (Fin 3)} {F : Set (Fin 2)}
    (h : ∀ e : Fin 2, e ∈ F ↔ ¬ (e.castSucc ∈ X ↔ e.succ ∈ X)) : threePath.cutEdges X = F :=
  Set.ext fun e => threePath_mem_cutEdges.trans (h e).symm

/-- A cut of the path that both edges cross weighs `2`. -/
theorem threePath_cutWeight_eq_two {X : Set (Fin 3)}
    (h : ∀ e : Fin 2, ¬ (e.castSucc ∈ X ↔ e.succ ∈ X)) : threePath.cutWeight X = 2 := by
  have hc : threePath.cutEdges X = {0, 1} := threePath_cutEdges_eq fun e => by
    fin_cases e <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Set.mem_insert_iff,
      Set.mem_singleton_iff, true_or, or_true, true_iff] <;> exact h _
  rw [threePath_cutWeight, hc, finsum_mem_pair zero_ne_one]
  norm_num

/-- The system of p-cuts of the path `0 - 1 - 2`: the sides of its two cuts of one edge. Every
cut of one edge is a minimum cut (`threePath_isMinCut`); the cut of `{1}` has both edges and weighs
more; and two cuts of a set of three elements are never transversal (`not_transversal_fin_three`). -/
theorem pSystem_threePath :
    pSystem threePath = ({{0}, {1, 2}, {0, 1}, {2}} : Set (Set (Fin 3))) := by
  have hc₀ : threePath.cutEdges {0} = {0} := threePath_cutEdges_eq fun e => by
    fin_cases e <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.castSucc_zero,
      Fin.castSucc_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Set.mem_singleton_iff,
      Fin.reduceEq, one_ne_zero, iff_false, not_true_eq_false, not_false_eq_true]
  have hc₁ : threePath.cutEdges {0, 1} = {1} := threePath_cutEdges_eq fun e => by
    fin_cases e <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.castSucc_zero,
      Fin.castSucc_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Set.mem_insert_iff,
      Set.mem_singleton_iff, Fin.reduceEq, or_false, or_true, iff_false, not_true_eq_false,
      not_false_eq_true]
  have hmin₁ : threePath.IsMinCut {0, 1} := threePath_isMinCut ⟨0, Set.mem_insert _ _⟩ ⟨2, by
    simp only [Fin.isValue, Set.mem_compl_iff, Set.mem_insert_iff, Fin.reduceEq,
      Set.mem_singleton_iff, or_self, not_false_eq_true]⟩ hc₁
  have hw₁ : threePath.cutWeight {0, 1} = 1 := by
    rw [threePath_cutWeight, hc₁, finsum_mem_singleton]
  ext X
  constructor
  · rintro ⟨⟨hX, hXc, hle⟩, -⟩
    have hle₁ := hle _ hmin₁.1 hmin₁.2.1
    rw [hw₁] at hle₁
    by_cases h₀ : (0 : Fin 3) ∈ X <;> by_cases h₁ : (1 : Fin 3) ∈ X <;>
      by_cases h₂ : (2 : Fin 3) ∈ X
    · obtain ⟨v, hv⟩ := hXc
      fin_cases v <;> contradiction
    · have : X = {0, 1} := by
        ext v
        fin_cases v <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Set.mem_insert_iff, Set.mem_singleton_iff, Fin.reduceEq, zero_ne_one, one_ne_zero,
          or_false, or_true, or_self, h₀, h₁, h₂]
      rw [this]
      exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    · have := threePath_cutWeight_eq_two (X := X) fun e => by
        fin_cases e <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.castSucc_zero,
          Fin.castSucc_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, h₀, h₁, h₂, iff_false,
          iff_true, not_true_eq_false, not_false_eq_true]
      linarith
    · have : X = {0} := by
        ext v
        fin_cases v <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Set.mem_singleton_iff, Fin.reduceEq, one_ne_zero, h₀, h₁, h₂]
      rw [this]
      exact Set.mem_insert _ _
    · have : X = {1, 2} := by
        ext v
        fin_cases v <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Set.mem_insert_iff, Set.mem_singleton_iff, Fin.reduceEq, zero_ne_one, or_false,
          or_true, or_self, h₀, h₁, h₂]
      rw [this]
      exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · have := threePath_cutWeight_eq_two (X := X) fun e => by
        fin_cases e <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.castSucc_zero,
          Fin.castSucc_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, h₀, h₁, h₂, iff_false,
          iff_true, not_true_eq_false, not_false_eq_true]
      linarith
    · have : X = {2} := by
        ext v
        fin_cases v <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Set.mem_singleton_iff, Fin.reduceEq, h₀, h₁, h₂]
      rw [this]
      exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
    · obtain ⟨v, hv⟩ := hX
      fin_cases v <;> contradiction
  · intro hX
    refine ⟨?_, fun Y _ => not_transversal_fin_three X Y⟩
    rcases hX with rfl | rfl | rfl | rfl
    · refine threePath_isMinCut ⟨0, rfl⟩ ⟨1, by
        simp only [Fin.isValue, Set.mem_compl_iff, Set.mem_singleton_iff, one_ne_zero,
          not_false_eq_true]⟩ hc₀
    · refine threePath_isMinCut ⟨1, Set.mem_insert _ _⟩ ⟨0, by
        simp only [Fin.isValue, Set.mem_compl_iff, Set.mem_insert_iff, zero_ne_one,
          Set.mem_singleton_iff, Fin.reduceEq, or_self, not_false_eq_true]⟩ (e := 0)
        (threePath_cutEdges_eq fun e => by
          fin_cases e <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.castSucc_zero,
            Fin.castSucc_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Set.mem_insert_iff,
            Set.mem_singleton_iff, Fin.reduceEq, or_false, or_true, or_self, iff_true,
            not_true_eq_false, not_false_eq_true])
    · exact hmin₁
    · refine threePath_isMinCut ⟨2, rfl⟩ ⟨0, by
        simp only [Fin.isValue, Set.mem_compl_iff, Set.mem_singleton_iff, Fin.reduceEq,
          not_false_eq_true]⟩ (e := 1)
        (threePath_cutEdges_eq fun e => by
          fin_cases e <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.castSucc_zero,
            Fin.castSucc_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Set.mem_singleton_iff,
            Fin.reduceEq, zero_ne_one, iff_true, not_true_eq_false,
            not_false_eq_true])

/-- **The attribution of the vertices to the bundles is false as printed** (`attributed-false`),
p. 294 of the original. The original puts a vertex in a bundle of the p-cuts of a graph when it lies
between any two cuts of the bundle (`AttributedAsPrinted`), and says that every vertex lies in exactly
one bundle. For a bundle with one cut, the condition holds for every vertex. The path `0 - 1 - 2` with
unit weights is connected, with positive weights, and its system of p-cuts is
`{{0}, {1, 2}, {0, 1}, {2}}` (`pSystem_threePath`). Its bundles `branches (pSystem threePath) {0}` and
`branches (pSystem threePath) {2}`, at the ends of the path, have one cut each, and the vertex `1` lies
in both, as well as in the bundle of the two cuts. The translation adds a rule for a bundle with one cut,
which `Attributed` follows, and with it every vertex is attributed to exactly one bundle
(`IsParallelSystem.existsUnique_attributed`). -/
theorem attributed_false :
    threePath.Connected ∧ threePath.Positive ∧
      ¬ ∀ v, ∃! B, IsBundle (pSystem threePath) B ∧ AttributedAsPrinted B v := by
  refine ⟨threePath_connected, threePath_positive, fun hu => ?_⟩
  -- The bundle of a cut and its side of one element consists of this cut.
  have single : ∀ x : Fin 3, branches (pSystem threePath) {x} = {{x}ᶜ} := by
    intro x
    have : {Y | Y ⊂ {x} ∧ Neighboring (pSystem threePath) {x} Y} = ∅ :=
      Set.eq_empty_of_forall_notMem fun Y hY =>
        hY.2.2.1.1.1.ne_empty (Set.ssubset_singleton_iff.1 hY.1)
    rw [branches, this, insert_empty_eq]
  -- The rule holds for every vertex and a bundle with one cut.
  have one : ∀ Z : Set (Fin 3), AttributedAsPrinted {Z} 1 := by
    rintro Z Y rfl Y' rfl hne
    exact absurd rfl hne
  have h₀ : ({0} : Set (Fin 3)) ∈ pSystem threePath := by
    rw [pSystem_threePath]
    exact Set.mem_insert _ _
  have h₂ : ({2} : Set (Fin 3)) ∈ pSystem threePath := by
    rw [pSystem_threePath]
    exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
  obtain ⟨B, -, hB⟩ := hu 1
  have e₀ := hB _ ⟨Or.inl ⟨{0}, h₀, (single 0).symm⟩, one _⟩
  have e₂ := hB _ ⟨Or.inl ⟨{2}, h₂, (single 2).symm⟩, one _⟩
  rw [← e₂, Set.singleton_eq_singleton_iff, compl_inj_iff, Set.singleton_eq_singleton_iff] at e₀
  simp only [Fin.reduceEq] at e₀

end Dinitz1976
