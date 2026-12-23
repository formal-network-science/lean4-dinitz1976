module

public import Dinitz1976.Plants

/-! # The weights between the pairs of vertices determine the cuts

Two weighted graphs whose vertices correspond, with the same weight between corresponding pairs, have
corresponding minimum cuts and proper cuts. This relates a cycle whose parallel edges are not merged
(the graph `G_S`, or a graph of footnote 3) to a cycle in the usual sense. -/

@[expose] public section

namespace Dinitz1976

variable {V V' E E' : Type*}

namespace WeightedGraph

/-- The graphs `H` and `G` have the same weight between the vertices that correspond by `x`. -/
def SameWeights (H : WeightedGraph V' E') (G : WeightedGraph V E) (x : V' ≃ V) : Prop :=
  ∀ a b, a ≠ b → G.between {x a} {x b} = H.between {a} {b}

variable {H : WeightedGraph V' E'} {G : WeightedGraph V E} {x : V' ≃ V} [Finite E] [Finite E']

theorem SameWeights.between_eq [Finite V'] (h : SameWeights H G x) {P Q : Set V'}
    (hd : Disjoint P Q) : G.between (x '' P) (x '' Q) = H.between P Q := by
  have hdi : ∀ {S T : Set V'}, Disjoint S T → Disjoint (x '' S) (x '' T) := fun hd =>
    (Set.disjoint_image_iff x.injective).2 hd
  induction P, P.toFinite using Set.Finite.induction_on with
  | empty => simp
  | @insert a P ha _ ih =>
    rw [Set.insert_eq] at hd ⊢
    obtain ⟨hda, hdP⟩ := Set.disjoint_union_left.1 hd
    have haP : Disjoint {a} P := Set.disjoint_singleton_left.2 ha
    have hone : G.between (x '' {a}) (x '' Q) = H.between {a} Q := by
      clear ih hd hdP
      induction Q, Q.toFinite using Set.Finite.induction_on with
      | empty => simp
      | @insert b Q hb _ ih =>
        rw [Set.insert_eq] at hda ⊢
        obtain ⟨hab, haQ⟩ := Set.disjoint_union_right.1 hda
        have hbQ : Disjoint {b} Q := Set.disjoint_singleton_left.2 hb
        rw [Set.image_union, between_union_right (hdi hbQ) (hdi hab), between_union_right hbQ hab,
          ih haQ, Set.image_singleton, Set.image_singleton,
          h a b (fun he => by simp [he] at hab)]
    rw [Set.image_union, between_union_left (hdi haP) (hdi hda), between_union_left haP hda, hone,
      ih hdP]

theorem SameWeights.cutWeight_eq [Finite V'] (h : SameWeights H G x) (P : Set V') :
    G.cutWeight (x '' P) = H.cutWeight P := by
  rw [cutWeight, cutWeight, ← h.between_eq disjoint_compl_right, Set.image_compl_eq x.bijective]

theorem SameWeights.isMinCut_iff [Finite V'] (h : SameWeights H G x) {P : Set V'} :
    G.IsMinCut (x '' P) ↔ H.IsMinCut P := by
  unfold IsMinCut
  rw [← Set.image_compl_eq x.bijective, Set.image_nonempty, Set.image_nonempty]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h' Q hQ hQc => ?_, fun h' Q hQ hQc => ?_⟩
  · rw [← h.cutWeight_eq, ← h.cutWeight_eq]
    exact h' _ (hQ.image x) (by rw [← Set.image_compl_eq x.bijective]; exact hQc.image x)
  · obtain ⟨Q, rfl⟩ := x.surjective.image_surjective Q
    rw [← Set.image_compl_eq x.bijective, Set.image_nonempty] at hQc
    rw [h.cutWeight_eq, h.cutWeight_eq]
    exact h' Q (Set.image_nonempty.1 hQ) hQc

omit [Finite E] [Finite E'] in
theorem graphOn_compl_cutEdges_adj {X : Set V} {a b : V} :
    (G.graphOn (G.cutEdges X)ᶜ).Adj a b ↔
      a ≠ b ∧ (a ∈ X ↔ b ∈ X) ∧ (G.edgesBetween {a} {b}).Nonempty := by
  rw [graphOn_adj]
  constructor
  · rintro ⟨⟨e, he, hab⟩, hne⟩
    refine ⟨hne, ?_, e, a, rfl, b, rfl, hab⟩
    by_contra hcon
    exact he (mem_cutEdges_iff.2 (hab ▸ Sym2.crosses_mk.2 hcon))
  · rintro ⟨hne, hX, e, a', rfl, b', rfl, he⟩
    refine ⟨⟨e, fun hcut => ?_, he⟩, hne⟩
    rw [mem_cutEdges_iff, he, Sym2.crosses_mk] at hcut
    exact hcut hX

theorem SameWeights.isProperCut_iff (h : SameWeights H G x) (hH : H.Positive) (hG : G.Positive)
    {P : Set V'} : G.IsProperCut (x '' P) ↔ H.IsProperCut P := by
  let i : H.graphOn (H.cutEdges P)ᶜ ≃g G.graphOn (G.cutEdges (x '' P))ᶜ :=
    { toEquiv := x
      map_rel_iff' := fun {a b} => by
        rw [graphOn_compl_cutEdges_adj, graphOn_compl_cutEdges_adj]
        by_cases hab : a = b
        · simp [hab]
        · simp only [← between_pos_iff hG, ← between_pos_iff hH, h a b hab, ne_eq,
            EmbeddingLike.apply_eq_iff_eq, x.injective.mem_set_image] }
  rw [IsProperCut, IsProperCut, Nat.card_congr i.connectedComponentEquiv]

end WeightedGraph

/-! ### The cycle -/

theorem crosses_arc_iff {k : ℕ} {i j v : Fin (k + 3)} (hij : i < j) :
    Sym2.Crosses {u | i < u ∧ u ≤ j} s(v, v + 1) ↔ v = i ∨ v = j := by
  rw [Sym2.crosses_mk]
  simp only [Set.mem_ofPred_eq, Fin.lt_def, Fin.le_def, Fin.ext_iff, Fin.val_add_one, Fin.val_last]
    at hij ⊢
  have := j.isLt
  have := v.isLt
  split_ifs <;> omega

theorem exists_eq_of_mem_cycleGraph {k : ℕ} {e : Sym2 (Fin (k + 3))}
    (he : e ∈ (SimpleGraph.cycleGraph (k + 3)).edgeSet) : ∃ v, e = s(v, v + 1) := by
  induction e using Sym2.ind with
  | h a b =>
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.cycleGraph_adj] at he
    rcases he with h | h
    · exact ⟨b, by rw [Sym2.eq_swap, ← h, add_sub_cancel]⟩
    · exact ⟨a, by rw [← h, add_sub_cancel]⟩

theorem mem_edgeSet_cycleGraph {k : ℕ} (v : Fin (k + 3)) :
    s(v, v + 1) ∈ (SimpleGraph.cycleGraph (k + 3)).edgeSet := by
  rw [SimpleGraph.mem_edgeSet, SimpleGraph.cycleGraph_adj]
  exact Or.inr (add_sub_cancel_left v 1)

theorem eq_of_edge_eq {k : ℕ} {v w : Fin (k + 3)} (h : s(v, v + 1) = s(w, w + 1)) : v = w := by
  rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨h₁, h₂⟩
  · exact h
  · simp only [Fin.ext_iff, Fin.val_add_one, Fin.val_last] at h₁ h₂ ⊢
    split_ifs at h₁ h₂ <;> omega

/-- A simple cycle of the cycle contains all of its edges. -/
theorem mem_edges_of_isCycle {k : ℕ} {u : Fin (k + 3)}
    {C : (SimpleGraph.cycleGraph (k + 3)).Walk u u} (hC : C.IsCycle) (v : Fin (k + 3)) :
    s(v, v + 1) ∈ C.edges := by
  obtain ⟨e, he⟩ : ∃ e, e ∈ C.edges := by
    cases C with
    | nil => exact absurd rfl hC.ne_nil
    | cons h p => exact ⟨_, List.mem_cons_self⟩
  obtain ⟨w, rfl⟩ := exists_eq_of_mem_cycleGraph (C.edges_subset_edgeSet he)
  by_cases hvw : v = w
  · rwa [hvw]
  -- The arc between the two edges is a cut with these two edges only.
  obtain ⟨X, hX⟩ : ∃ X : Set (Fin (k + 3)), ∀ z, Sym2.Crosses X s(z, z + 1) ↔ z = v ∨ z = w := by
    rcases lt_or_gt_of_ne hvw with h | h
    · exact ⟨_, fun z => crosses_arc_iff h⟩
    · exact ⟨_, fun z => (crosses_arc_iff h).trans or_comm⟩
  obtain ⟨f, hf, hfw, hfX⟩ := hC.exists_other_crosses he ((hX w).2 (Or.inr rfl))
  obtain ⟨z, rfl⟩ := exists_eq_of_mem_cycleGraph (C.edges_subset_edgeSet hf)
  rcases (hX z).1 hfX with rfl | rfl
  · exact hf
  · exact absurd rfl hfw

theorem isCyclicEdge_cycleGraph {k : ℕ} {e : Sym2 (Fin (k + 3))}
    (he : e ∈ (SimpleGraph.cycleGraph (k + 3)).edgeSet) :
    IsCyclicEdge (SimpleGraph.cycleGraph (k + 3)) e := by
  obtain ⟨v, rfl⟩ := exists_eq_of_mem_cycleGraph he
  exact ⟨_, _, SimpleGraph.cycleGraph.isCycle_cycle, mem_edges_of_isCycle
    SimpleGraph.cycleGraph.isCycle_cycle v⟩

/-- A cycle is a plant. -/
theorem isPlant_cycleGraph (k : ℕ) : IsPlant (SimpleGraph.cycleGraph (k + 3)) := by
  refine isPlant_iff_edgeInOneCycle.2 ⟨SimpleGraph.connected_cycleGraph_add_one, fun u v C D hC hD _ _ _ => ?_⟩
  refine toSubgraph_eq_of_edges hC hD fun e => ⟨fun he => ?_, fun he => ?_⟩
  · obtain ⟨z, rfl⟩ := exists_eq_of_mem_cycleGraph (C.edges_subset_edgeSet he)
    exact mem_edges_of_isCycle hD z
  · obtain ⟨z, rfl⟩ := exists_eq_of_mem_cycleGraph (D.edges_subset_edgeSet he)
    exact mem_edges_of_isCycle hC z

theorem between_cPlant_cycleGraph {k : ℕ} (c : ℝ) {i j : Fin (k + 3)} :
    ((SimpleGraph.cycleGraph (k + 3)).Adj i j →
      (cPlant (SimpleGraph.cycleGraph (k + 3)) c).between {i} {j} = c / 2) ∧
    (¬ (SimpleGraph.cycleGraph (k + 3)).Adj i j →
      (cPlant (SimpleGraph.cycleGraph (k + 3)) c).between {i} {j} = 0) := by
  constructor
  · intro h
    have : (cPlant (SimpleGraph.cycleGraph (k + 3)) c).edgesBetween {i} {j} = {⟨s(i, j), h⟩} := by
      ext e
      constructor
      · rintro ⟨_, rfl, _, rfl, he⟩
        exact Subtype.ext he
      · rintro rfl
        exact ⟨i, rfl, j, rfl, rfl⟩
    rw [WeightedGraph.between, this, finsum_mem_singleton]
    simp only [cPlant]
    exact ite_eq_left (isCyclicEdge_cycleGraph h)
  · intro h
    have : (cPlant (SimpleGraph.cycleGraph (k + 3)) c).edgesBetween {i} {j} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro e ⟨i', hi, j', hj, he⟩
      rw [Set.mem_singleton_iff] at hi hj
      have he' : e.1 = s(i, j) := by rw [← hi, ← hj]; exact he
      exact h (by have := e.2; rwa [he'] at this)
    rw [WeightedGraph.between, this, finsum_mem_empty]

/-- The arc of the cycle from `i + 1` to `j`. -/
def arc {k : ℕ} (i j : Fin (k + 3)) : Set (Fin (k + 3)) := {u | i < u ∧ u ≤ j}

theorem cutEdgeSet_arc {k : ℕ} {i j : Fin (k + 3)} (hij : i < j) :
    cutEdgeSet (SimpleGraph.cycleGraph (k + 3)) (arc i j) = {s(i, i + 1), s(j, j + 1)} := by
  ext e
  constructor
  · rintro ⟨he, hc⟩
    obtain ⟨z, rfl⟩ := exists_eq_of_mem_cycleGraph he
    rcases (crosses_arc_iff hij).1 hc with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨mem_edgeSet_cycleGraph i, (crosses_arc_iff hij).2 (Or.inl rfl)⟩
    · exact ⟨mem_edgeSet_cycleGraph j, (crosses_arc_iff hij).2 (Or.inr rfl)⟩

/-- The minimum cuts of a `c`-cycle are the cuts between an arc and the rest of the cycle. -/
theorem isMinCut_cycleGraph_iff {k : ℕ} {c : ℝ} (hc : 0 < c) {Q : Set (Fin (k + 3))} :
    (cPlant (SimpleGraph.cycleGraph (k + 3)) c).IsMinCut Q ↔
      ∃ i j, i < j ∧ (Q = arc i j ∨ Q = (arc i j)ᶜ) := by
  have hP := isPlant_cycleGraph k
  rw [hP.isMinCut_iff hc]
  constructor
  · intro hQ
    rcases (hP.isProperCut_iff c Q).1 hQ with ⟨e, he, h⟩ | ⟨e, f, u, C, hef, -, he, hf, h⟩
    · have heQ : e ∈ cutEdgeSet (SimpleGraph.cycleGraph (k + 3)) Q := h ▸ rfl
      exact absurd (isCyclicEdge_cycleGraph heQ.1) he
    · obtain ⟨i, rfl⟩ := exists_eq_of_mem_cycleGraph (C.edges_subset_edgeSet he)
      obtain ⟨j, rfl⟩ := exists_eq_of_mem_cycleGraph (C.edges_subset_edgeSet hf)
      have hij : i ≠ j := fun h' => hef (h' ▸ rfl)
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · exact ⟨i, j, hlt, eq_or_eq_compl_of_cutEdgeSet_eq hP.1 (h.trans (cutEdgeSet_arc hlt).symm)⟩
      · exact ⟨j, i, hlt, eq_or_eq_compl_of_cutEdgeSet_eq hP.1
          (h.trans ((Set.pair_comm _ _).trans (cutEdgeSet_arc hlt).symm))⟩
  · have key : ∀ i j : Fin (k + 3), i < j →
        (cPlant (SimpleGraph.cycleGraph (k + 3)) c).IsProperCut (arc i j) := fun i j hij =>
      isProperCut_of_cutEdgeSet_eq_pair hP.1 c (fun he => hij.ne (eq_of_edge_eq he))
        (isCyclicEdge_cycleGraph (mem_edgeSet_cycleGraph j)) (cutEdgeSet_arc hij)
    rintro ⟨i, j, hij, rfl | rfl⟩
    · exact key i j hij
    · exact WeightedGraph.isProperCut_compl_iff.2 (key i j hij)

end Dinitz1976
