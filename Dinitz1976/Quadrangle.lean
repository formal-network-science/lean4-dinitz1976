module

public import Dinitz1976.Cuts
public import Dinitz1976.Parallel.System

/-! # Section 3: the lemma on a quadrangle, and the classes of the minimum cuts -/

@[expose] public section

namespace Dinitz1976

universe u v

variable {V : Type u} {E : Type v} {G : WeightedGraph V E}

/-- **Lemma on a quadrangle** (`quadrangle`), pp. 296-297. Two transversal minimum cuts
`(A₁ ∪ A₂, A₃ ∪ A₄)` and `(A₁ ∪ A₄, A₂ ∪ A₃)` part the vertices into four nonempty sets. The opposite
ones are joined by no weight, the consecutive ones by `ĉ / 2`, and each is a side of a minimum cut. -/
theorem quadrangle [Finite E] (hw : G.Positive) {A₁ A₂ A₃ A₄ : Set V}
    (h₁ : A₁.Nonempty) (h₂ : A₂.Nonempty) (h₃ : A₃.Nonempty) (h₄ : A₄.Nonempty)
    (hdisj : List.Pairwise Disjoint [A₁, A₂, A₃, A₄]) (hunion : A₁ ∪ A₂ ∪ A₃ ∪ A₄ = Set.univ)
    (hR' : G.IsMinCut (A₁ ∪ A₂)) (hR'' : G.IsMinCut (A₁ ∪ A₄)) :
    (G.between A₁ A₃ = 0 ∧ G.between A₂ A₄ = 0 ∧
      G.between A₁ A₂ = G.minWeight / 2 ∧ G.between A₂ A₃ = G.minWeight / 2 ∧
      G.between A₃ A₄ = G.minWeight / 2 ∧ G.between A₄ A₁ = G.minWeight / 2) ∧
    (G.IsMinCut A₁ ∧ G.IsMinCut A₂ ∧ G.IsMinCut A₃ ∧ G.IsMinCut A₄) := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true] at hdisj
  obtain ⟨⟨d₁₂, d₁₃, d₁₄⟩, ⟨d₂₃, d₂₄⟩, d₃₄⟩ := hdisj
  have hc : ∀ z, z ∈ A₁ ∨ z ∈ A₂ ∨ z ∈ A₃ ∨ z ∈ A₄ := fun z => by
    have : z ∈ A₁ ∪ A₂ ∪ A₃ ∪ A₄ := hunion ▸ Set.mem_univ z
    simpa only [Set.mem_union, or_assoc] using this
  have side : ∀ {S T : Set V}, Disjoint S T → (∀ z, z ∈ S ∨ z ∈ T) → Sᶜ = T := fun {S T} hd h => by
    ext z
    exact ⟨fun hz => (h z).resolve_left hz, fun hz hz' => Set.disjoint_left.1 hd hz' hz⟩
  have e₁ : A₁ᶜ = A₂ ∪ (A₃ ∪ A₄) := side (by simp [d₁₂, d₁₃, d₁₄]) fun z => by
    simpa only [Set.mem_union] using hc z
  have e₂ : A₂ᶜ = A₁ ∪ (A₃ ∪ A₄) := side (by simp [d₁₂.symm, d₂₃, d₂₄]) fun z => by
    have := hc z
    simp only [Set.mem_union]
    tauto
  have e₃ : A₃ᶜ = A₁ ∪ (A₂ ∪ A₄) := side (by simp [d₁₃.symm, d₂₃.symm, d₃₄]) fun z => by
    have := hc z
    simp only [Set.mem_union]
    tauto
  have e₄ : A₄ᶜ = A₁ ∪ (A₂ ∪ A₃) := side (by simp [d₁₄.symm, d₂₄.symm, d₃₄.symm]) fun z => by
    have := hc z
    simp only [Set.mem_union]
    tauto
  have e₁₂ : (A₁ ∪ A₂)ᶜ = A₃ ∪ A₄ := side (by simp [d₁₃, d₁₄, d₂₃, d₂₄]) fun z => by
    have := hc z
    simp only [Set.mem_union]
    tauto
  have e₁₄ : (A₁ ∪ A₄)ᶜ = A₂ ∪ A₃ := side (by simp [d₁₂, d₁₃, d₂₄.symm, d₃₄.symm]) fun z => by
    have := hc z
    simp only [Set.mem_union]
    tauto
  -- The weights of the six cuts, in the weights between the four sets.
  have w₁₂ : G.cutWeight (A₁ ∪ A₂) = G.between A₁ A₃ + G.between A₁ A₄ +
      (G.between A₂ A₃ + G.between A₂ A₄) := by
    rw [WeightedGraph.cutWeight, e₁₂, WeightedGraph.between_union_left d₁₂ (by simp [d₁₃, d₁₄]),
      WeightedGraph.between_union_right d₃₄ d₁₃, WeightedGraph.between_union_right d₃₄ d₂₃]
  have w₁₄ : G.cutWeight (A₁ ∪ A₄) = G.between A₁ A₂ + G.between A₁ A₃ +
      (G.between A₂ A₄ + G.between A₃ A₄) := by
    rw [WeightedGraph.cutWeight, e₁₄, WeightedGraph.between_union_left d₁₄ (by simp [d₁₂, d₁₃]),
      WeightedGraph.between_union_right d₂₃ d₁₂, WeightedGraph.between_union_right d₂₃ d₂₄.symm,
      WeightedGraph.between_comm A₄ A₂, WeightedGraph.between_comm A₄ A₃]
  have w₁ : G.cutWeight A₁ = G.between A₁ A₂ + (G.between A₁ A₃ + G.between A₁ A₄) := by
    rw [WeightedGraph.cutWeight_eq_add e₁ (by simp [d₂₃, d₂₄]),
      WeightedGraph.between_union_right d₃₄ d₁₃]
  have w₂ : G.cutWeight A₂ = G.between A₁ A₂ + (G.between A₂ A₃ + G.between A₂ A₄) := by
    rw [WeightedGraph.cutWeight_eq_add e₂ (by simp [d₁₃, d₁₄]),
      WeightedGraph.between_union_right d₃₄ d₂₃, WeightedGraph.between_comm A₂ A₁]
  have w₃ : G.cutWeight A₃ = G.between A₁ A₃ + (G.between A₂ A₃ + G.between A₃ A₄) := by
    rw [WeightedGraph.cutWeight_eq_add e₃ (by simp [d₁₂, d₁₄]),
      WeightedGraph.between_union_right d₂₄ d₂₃.symm, WeightedGraph.between_comm A₃ A₁,
      WeightedGraph.between_comm A₃ A₂]
  have w₄ : G.cutWeight A₄ = G.between A₁ A₄ + (G.between A₂ A₄ + G.between A₃ A₄) := by
    rw [WeightedGraph.cutWeight_eq_add e₄ (by simp [d₁₂, d₁₃]),
      WeightedGraph.between_union_right d₂₃ d₂₄.symm, WeightedGraph.between_comm A₄ A₁,
      WeightedGraph.between_comm A₄ A₂, WeightedGraph.between_comm A₄ A₃]
  have hle : ∀ {S : Set V}, S.Nonempty → Sᶜ.Nonempty → G.minWeight ≤ G.cutWeight S := fun hS hSc =>
    hR'.cutWeight_eq ▸ hR'.2.2 _ hS hSc
  have n₁ : A₁ᶜ.Nonempty := e₁ ▸ h₂.inl
  have n₂ : A₂ᶜ.Nonempty := e₂ ▸ h₁.inl
  have n₃ : A₃ᶜ.Nonempty := e₃ ▸ h₁.inl
  have n₄ : A₄ᶜ.Nonempty := e₄ ▸ h₁.inl
  have l₁ := hle h₁ n₁
  have l₂ := hle h₂ n₂
  have l₃ := hle h₃ n₃
  have l₄ := hle h₄ n₄
  have m₁₂ := hR'.cutWeight_eq
  have m₁₄ := hR''.cutWeight_eq
  have p₁₃ := WeightedGraph.between_nonneg hw A₁ A₃
  have p₂₄ := WeightedGraph.between_nonneg hw A₂ A₄
  rw [w₁₂] at m₁₂
  rw [w₁₄] at m₁₄
  have min_of : ∀ {S : Set V}, S.Nonempty → Sᶜ.Nonempty → G.cutWeight S = G.minWeight →
      G.IsMinCut S := fun hS hSc h => ⟨hS, hSc, fun Y hY hYc => h ▸ hle hY hYc⟩
  -- The two displayed lines: `2ĉ ≤ ½ Σ c(R_{A_i}) = Σ c(A_i, A_j)`, and `2ĉ = c(R') + c(R'')`.
  have hsum : 2 * G.minWeight ≤ G.between A₁ A₂ + G.between A₁ A₃ + G.between A₁ A₄ +
      G.between A₂ A₃ + G.between A₂ A₄ + G.between A₃ A₄ := by linarith
  have htwo : 2 * G.minWeight = G.between A₁ A₃ + G.between A₂ A₄ + (G.between A₁ A₂ +
      G.between A₁ A₃ + G.between A₁ A₄ + G.between A₂ A₃ + G.between A₂ A₄ + G.between A₃ A₄) := by
    linarith
  -- Their comparison gives `c(A₁, A₃) + c(A₂, A₄) ≤ 0`.
  have hopp : G.between A₁ A₃ + G.between A₂ A₄ ≤ 0 := by linarith
  have o₁₃ : G.between A₁ A₃ = 0 := by linarith
  have o₂₄ : G.between A₂ A₄ = 0 := by linarith
  -- So the four corner cuts have the total weight `4ĉ`, and each has the weight `ĉ`.
  have c₁ : G.cutWeight A₁ = G.minWeight := by linarith
  have c₂ : G.cutWeight A₂ = G.minWeight := by linarith
  have c₃ : G.cutWeight A₃ = G.minWeight := by linarith
  have c₄ : G.cutWeight A₄ = G.minWeight := by linarith
  -- With `d = c(A₁, A₂)`, the next weights are `ĉ - d`, `d` and `ĉ - d`, and `2d = c(R'') = ĉ`.
  obtain ⟨d, hd⟩ : ∃ d, G.between A₁ A₂ = d := ⟨_, rfl⟩
  have d₁₄' : G.between A₁ A₄ = G.minWeight - d := by linarith
  have d₂₃' : G.between A₂ A₃ = G.minWeight - d := by linarith
  have d₃₄' : G.between A₃ A₄ = d := by linarith
  have hd₂ : 2 * d = G.minWeight := by linarith
  rw [WeightedGraph.between_comm A₄ A₁]
  exact ⟨⟨o₁₃, o₂₄, by linarith, by linarith, by linarith, by linarith⟩, min_of h₁ n₁ c₁,
    min_of h₂ n₂ c₂, min_of h₃ n₃ c₃, min_of h₄ n₄ c₄⟩

/-- **Theorem on crossing minimum cuts** (`crossing`), p. 297, in its closest correct form. The original
prints it with the one condition that `X ∩ Y` is nonempty, and concludes that `(X ∪ Y, Xᶜ ∪ Yᶜ)` is a
minimum cut, a pair of sets that is a partition only when `X = Y`. As printed it is false
(`crossing_false`). Here the condition that `Xᶜ ∩ Yᶜ` is nonempty is added, and the conclusion is for
`(X ∩ Y, Xᶜ ∪ Yᶜ)`, as the proof of the proposition on the classes (p. 298) applies the theorem. -/
theorem crossing [Finite E] (hw : G.Positive) {X Y : Set V} (hX : G.IsMinCut X) (hY : G.IsMinCut Y)
    (h₁ : (X ∩ Y).Nonempty) (h₂ : (Xᶜ ∩ Yᶜ).Nonempty) : G.IsMinCut (X ∩ Y) := by
  rcases (X ∩ Yᶜ).eq_empty_or_nonempty with h₃ | h₃
  · rwa [Set.inter_eq_left.2 (by rwa [← Set.sdiff_eq, Set.sdiff_eq_empty] at h₃)]
  rcases (Xᶜ ∩ Y).eq_empty_or_nonempty with h₄ | h₄
  · rwa [Set.inter_eq_right.2 (by rwa [Set.inter_comm, ← Set.sdiff_eq, Set.sdiff_eq_empty] at h₄)]
  refine (quadrangle hw h₁ h₃ h₂ h₄ ?_ ?_ ?_ ?_).2.1
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true]
    simp only [Set.disjoint_left, Set.mem_inter_iff, Set.mem_compl_iff]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> intro z <;> tauto
  · ext z
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_univ, iff_true]
    tauto
  · rwa [Set.inter_union_compl]
  · rwa [Set.inter_comm X Y, Set.inter_comm Xᶜ Y, Set.inter_union_compl]

/-- With positive weights, an edge of a cut weighs at most the cut. -/
theorem WeightedGraph.weight_le_cutWeight [Finite E] (hw : G.Positive) {X : Set V} {e : E}
    (he : e ∈ G.cutEdges X) : G.weight e ≤ G.cutWeight X := by
  rw [WeightedGraph.cutWeight, WeightedGraph.between,
    finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)]
  exact Finset.single_le_sum (fun e _ => (hw e).le) ((Set.Finite.mem_toFinset _).2 he)

/-- The path `0 - 1 - 2` with unit weights: the edge `i` joins the vertices `i` and `i + 1`. -/
def threePath : WeightedGraph (Fin 3) (Fin 2) where
  ends i := s(i.castSucc, i.succ)
  weight _ := 1

theorem threePath_mem_cutEdges {X : Set (Fin 3)} {e : Fin 2} :
    e ∈ threePath.cutEdges X ↔ ¬ (e.castSucc ∈ X ↔ e.succ ∈ X) :=
  WeightedGraph.mem_cutEdges_iff.trans Sym2.crosses_mk

theorem threePath_cutWeight (X : Set (Fin 3)) :
    threePath.cutWeight X = ∑ᶠ e ∈ threePath.cutEdges X, (1 : ℝ) := rfl

theorem threePath_connected : threePath.Connected := by
  refine WeightedGraph.connected_iff.2 ⟨inferInstance, fun X ⟨a, ha⟩ ⟨b, hb⟩ => ?_⟩
  by_contra h
  have h₀ : (0 : Fin 3) ∈ X ↔ (1 : Fin 3) ∈ X :=
    not_not.1 fun h' => h ⟨0, threePath_mem_cutEdges.2 h'⟩
  have h₁ : (1 : Fin 3) ∈ X ↔ (2 : Fin 3) ∈ X :=
    not_not.1 fun h' => h ⟨1, threePath_mem_cutEdges.2 h'⟩
  have key : ∀ v : Fin 3, v ∈ X ↔ (0 : Fin 3) ∈ X := by
    intro v
    fin_cases v
    exacts [Iff.rfl, h₀.symm, (h₀.trans h₁).symm]
  exact hb ((key b).2 ((key a).1 ha))

theorem threePath_positive : threePath.Positive := fun _ => one_pos

/-- A cut of the path with one edge is a minimum cut. -/
theorem threePath_isMinCut {X : Set (Fin 3)} (hX : X.Nonempty) (hXc : Xᶜ.Nonempty) {e : Fin 2}
    (he : threePath.cutEdges X = {e}) : threePath.IsMinCut X := by
  refine ⟨hX, hXc, fun Y hY hYc => ?_⟩
  obtain ⟨f, hf⟩ := (WeightedGraph.connected_iff.1 threePath_connected).2 Y hY hYc
  rw [threePath_cutWeight, he, finsum_mem_singleton]
  exact WeightedGraph.weight_le_cutWeight threePath_positive hf

/-- **The theorem on crossing minimum cuts is false as printed** (`crossing-false`), p. 297 of the
original. The original assumes only that `X ∩ Y` is nonempty, and concludes that
`(X ∪ Y, Xᶜ ∪ Yᶜ)` is a minimum cut. On the path `0 - 1 - 2` with unit weights, `{0, 1}` and
`{1, 2}` are sides of minimum cuts that meet in `{1}`. The cut of `{1}` has the weight `2`, and the
union `{0, 1, 2}` leaves no vertex to the other side: neither `X ∩ Y` nor `X ∪ Y` is a side of a
minimum cut. When `Xᶜ ∩ Yᶜ` is nonempty as well, `X ∩ Y` is a side of a minimum cut (`crossing`),
and so is `X ∪ Y`, the complement of `Xᶜ ∩ Yᶜ`, by `crossing` for `Xᶜ` and `Yᶜ`. -/
theorem crossing_false :
    (¬ ∀ (V E : Type) [Finite V] [Finite E] (G : WeightedGraph V E), G.Connected → G.Positive →
        ∀ X Y : Set V, G.IsMinCut X → G.IsMinCut Y → (X ∩ Y).Nonempty → G.IsMinCut (X ∩ Y)) ∧
      ¬ ∀ (V E : Type) [Finite V] [Finite E] (G : WeightedGraph V E), G.Connected → G.Positive →
        ∀ X Y : Set V, G.IsMinCut X → G.IsMinCut Y → (X ∩ Y).Nonempty → G.IsMinCut (X ∪ Y) := by
  have edges : ∀ (X : Set (Fin 3)) (F : Set (Fin 2)),
      (∀ e : Fin 2, e ∈ F ↔ ¬ (e.castSucc ∈ X ↔ e.succ ∈ X)) → threePath.cutEdges X = F :=
    fun X F h => Set.ext fun e => threePath_mem_cutEdges.trans (h e).symm
  have hc₁ : threePath.cutEdges {0, 1} = {1} := edges _ _ fun e => by
    fin_cases e <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.castSucc_zero,
      Fin.castSucc_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Set.mem_insert_iff,
      Set.mem_singleton_iff, Fin.reduceEq, or_false, or_true, iff_false, not_true_eq_false,
      not_false_eq_true]
  have hX : threePath.IsMinCut {0, 1} := threePath_isMinCut ⟨0, Set.mem_insert _ _⟩ ⟨2, by
    simp only [Fin.isValue, Set.mem_compl_iff, Set.mem_insert_iff, Fin.reduceEq,
      Set.mem_singleton_iff, or_self, not_false_eq_true]⟩ hc₁
  have hY : threePath.IsMinCut {1, 2} := threePath_isMinCut ⟨1, Set.mem_insert _ _⟩ ⟨0, by
    simp only [Fin.isValue, Set.mem_compl_iff, Set.mem_insert_iff, zero_ne_one,
      Set.mem_singleton_iff, Fin.reduceEq, or_self, not_false_eq_true]⟩ (e := 0)
    (edges _ _ fun e => by
      fin_cases e <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.castSucc_zero,
        Fin.castSucc_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Set.mem_insert_iff,
        Set.mem_singleton_iff, Fin.reduceEq, or_false, or_true, or_self, iff_true,
        not_true_eq_false, not_false_eq_true])
  have hXY : ({0, 1} ∩ {1, 2} : Set (Fin 3)) = {1} := by
    ext v
    fin_cases v <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.reduceEq, zero_ne_one,
      one_ne_zero, or_false, or_true, or_self, and_self, and_true, and_false]
  have hne : ({0, 1} ∩ {1, 2} : Set (Fin 3)).Nonempty :=
    ⟨1, Set.mem_insert_of_mem _ (Set.mem_singleton _), Set.mem_insert _ _⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · -- The cut of `{1}` has the two edges, and the weight `2`.
    have h₁ := h _ _ threePath threePath_connected threePath_positive _ _ hX hY hne
    rw [hXY] at h₁
    have h₂ := h₁.2.2 _ hX.1 hX.2.1
    have hc : threePath.cutEdges {1} = {0, 1} := edges _ _ fun e => by
      fin_cases e <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.castSucc_zero,
        Fin.castSucc_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Set.mem_insert_iff,
        Set.mem_singleton_iff, Fin.reduceEq, zero_ne_one, one_ne_zero, or_false, or_true, iff_true,
        iff_false, not_true_eq_false, not_false_eq_true]
    rw [threePath_cutWeight, threePath_cutWeight, hc, hc₁, finsum_mem_pair zero_ne_one,
      finsum_mem_singleton] at h₂
    linarith
  · -- The union is the set of all the vertices.
    obtain ⟨v, hv⟩ := (h _ _ threePath threePath_connected threePath_positive _ _ hX hY hne).2.1
    refine hv ?_
    fin_cases v <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true]

/-- An `L`-class of a collection `L` of cuts, given by their sides: a maximal set of vertices separated
by none of the cuts. -/
def IsCutClass (L : Set (Set V)) (C : Set V) : Prop :=
  C.Nonempty ∧ Maximal (fun C : Set V => ∀ X ∈ L, C ⊆ X ∨ C ⊆ Xᶜ) C

/-- The `L`-class of a vertex contains the vertices that no cut of `L` separates from it. -/
theorem isCutClass_iff (L : Set (Set V)) (C : Set V) :
    IsCutClass L C ↔ ∃ v, C = {w | ∀ X ∈ L, v ∈ X ↔ w ∈ X} := by
  have hclass : ∀ v, ∀ X ∈ L, {w | ∀ X ∈ L, v ∈ X ↔ w ∈ X} ⊆ X ∨
      {w | ∀ X ∈ L, v ∈ X ↔ w ∈ X} ⊆ Xᶜ := by
    intro v X hX
    by_cases hv : v ∈ X
    · exact Or.inl fun w hw => (hw X hX).1 hv
    · exact Or.inr fun w hw hwX => hv ((hw X hX).2 hwX)
  have hsub : ∀ v, ∀ D : Set V, (∀ X ∈ L, D ⊆ X ∨ D ⊆ Xᶜ) → v ∈ D →
      D ⊆ {w | ∀ X ∈ L, v ∈ X ↔ w ∈ X} := by
    intro v D hD hv w hw X hX
    rcases hD X hX with h | h
    · exact ⟨fun _ => h hw, fun _ => h hv⟩
    · exact ⟨fun h' => absurd h' (h hv), fun h' => absurd h' (h hw)⟩
  constructor
  · rintro ⟨⟨v, hv⟩, hC⟩
    exact ⟨v, (hsub v C hC.prop hv).antisymm (hC.le_of_ge (hclass v) (hsub v C hC.prop hv))⟩
  · rintro ⟨v, rfl⟩
    exact ⟨⟨v, fun _ _ => Iff.rfl⟩, hclass v, fun D hD hle => hsub v D hD (hle fun _ _ => Iff.rfl)⟩

/-- **The `L`-classes partition the vertices** (`classes-partition`), p. 298. -/
theorem isPartition_cutClass (L : Set (Set V)) : Setoid.IsPartition {C | IsCutClass L C} := by
  let r : Setoid V :=
    { r := fun v w => ∀ X ∈ L, v ∈ X ↔ w ∈ X
      iseqv := ⟨fun _ _ _ => Iff.rfl, fun h X hX => (h X hX).symm,
        fun h h' X hX => (h X hX).trans (h' X hX)⟩ }
  convert Setoid.isPartition_classes r using 1
  ext C
  rw [Set.mem_ofPred_eq, isCutClass_iff]
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨v, ?_⟩
    ext w
    exact forall₂_congr fun X _ => Iff.comm
  · rintro ⟨v, rfl⟩
    refine ⟨v, ?_⟩
    ext w
    exact forall₂_congr fun X _ => Iff.comm

/-- The sides of the p-cuts of a graph. -/
def pSystem (G : WeightedGraph V E) : Set (Set V) := {X | G.IsPCut X}

/-- Two vertices separated by a minimum cut are separated by a p-cut: by a minimum cut with a minimal
side that contains the first and not the second. -/
theorem exists_pCut_of_isMinCut [Finite V] [Finite E] (hw : G.Positive) {Z : Set V}
    (hZ : G.IsMinCut Z) {v₁ v₂ : V} (h₁ : v₁ ∈ Z) (h₂ : v₂ ∉ Z) :
    ∃ X, G.IsPCut X ∧ v₁ ∈ X ∧ v₂ ∉ X := by
  obtain ⟨X, -, hX⟩ := (Set.toFinite {X | G.IsMinCut X ∧ v₁ ∈ X ∧ v₂ ∉ X}).exists_le_minimal
    (show Z ∈ {X | G.IsMinCut X ∧ v₁ ∈ X ∧ v₂ ∉ X} from ⟨hZ, h₁, h₂⟩)
  obtain ⟨hXm, hv₁, hv₂⟩ := hX.prop
  -- A minimum cut transversal to it would give a smaller side, by the theorem on crossing cuts.
  have key : ∀ Y, G.IsMinCut Y → Transversal X Y → v₁ ∈ Y → False := by
    rintro Y hY ⟨h₁, ⟨z, hzX, hzY⟩, -, h₄⟩ hvY
    exact hzY (hX.le_of_le (y := X ∩ Y) ⟨crossing hw hXm hY h₁ h₄, ⟨hv₁, hvY⟩, fun h => hv₂ h.1⟩
      Set.inter_subset_left hzX).2
  refine ⟨X, ⟨hXm, fun Y hY hXY => ?_⟩, hv₁, hv₂⟩
  by_cases hvY : v₁ ∈ Y
  · exact key Y hY hXY hvY
  · refine key Yᶜ hY.compl ?_ hvY
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hXY
    exact ⟨h₂, by rwa [compl_compl], h₄, by rwa [compl_compl]⟩

/-- Two vertices that no p-cut separates are separated by no minimum cut. -/
theorem forall_isPCut_iff [Finite V] [Finite E] (hw : G.Positive) (v₁ v₂ : V) :
    (∀ X, G.IsPCut X → (v₁ ∈ X ↔ v₂ ∈ X)) ↔ ∀ X, G.IsMinCut X → (v₁ ∈ X ↔ v₂ ∈ X) := by
  refine ⟨fun h Z hZ => ?_, fun h X hX => h X hX.1⟩
  by_contra hcon
  rw [not_iff] at hcon
  by_cases hv : v₁ ∈ Z
  · obtain ⟨X, hX, hvX, hwX⟩ := exists_pCut_of_isMinCut hw hZ hv fun hw' => hcon.2 hw' hv
    exact hwX ((h X hX).1 hvX)
  · obtain ⟨X, hX, hwX, hvX⟩ := exists_pCut_of_isMinCut hw hZ (hcon.1 hv) hv
    exact hvX ((h X hX).2 hwX)

/-- **The p-cuts and the minimum cuts have the same classes** (`classes`), p. 298. -/
theorem isCutClass_pCut_iff [Finite V] [Finite E] (hw : G.Positive) (C : Set V) :
    IsCutClass (pSystem G) C ↔ IsCutClass {X | G.IsMinCut X} C := by
  rw [isCutClass_iff, isCutClass_iff]
  refine exists_congr fun v => ?_
  have : {w | ∀ X ∈ pSystem G, v ∈ X ↔ w ∈ X} = {w | ∀ X ∈ {X | G.IsMinCut X}, v ∈ X ↔ w ∈ X} := by
    ext w
    exact forall_isPCut_iff hw v w
  rw [this]

end Dinitz1976
