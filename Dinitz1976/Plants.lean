module

public import Dinitz1976.Cuts

/-! # Section 1: plants and their proper cuts

Properties I and II of a plant (p. 290), its proper cuts, and the minimum cuts of a `c`-plant (p. 291). -/

@[expose] public section

namespace Dinitz1976

universe u v

variable {W : Type u} {Γ : SimpleGraph W} {X Y : Set W} {c : ℝ}

/-! ### Properties I and II -/

/-- Property II: an edge belongs to at most one simple cycle. -/
def EdgeInOneCycle (Γ : SimpleGraph W) : Prop :=
  ∀ ⦃u v : W⦄ (C : Γ.Walk u u) (D : Γ.Walk v v), C.IsCycle → D.IsCycle →
    ∀ e ∈ C.edges, e ∈ D.edges → C.toSubgraph = D.toSubgraph

/-- Two cycles with the same subgraph have the same edges. -/
theorem mem_edges_iff_of_toSubgraph_eq {u v : W} {C : Γ.Walk u u} {D : Γ.Walk v v}
    (h : C.toSubgraph = D.toSubgraph) {e : Sym2 W} : e ∈ C.edges ↔ e ∈ D.edges := by
  rw [← SimpleGraph.Walk.mem_edges_toSubgraph, h, SimpleGraph.Walk.mem_edges_toSubgraph]

/-- Two cycles with the same edges have the same subgraph. -/
theorem toSubgraph_eq_of_edges {u v : W} {C : Γ.Walk u u} {D : Γ.Walk v v} (hC : C.IsCycle)
    (hD : D.IsCycle) (h : ∀ e, e ∈ C.edges ↔ e ∈ D.edges) : C.toSubgraph = D.toSubgraph := by
  refine SimpleGraph.Subgraph.ext ?_ ?_
  · ext w
    rw [SimpleGraph.Walk.mem_verts_toSubgraph, SimpleGraph.Walk.mem_verts_toSubgraph,
      SimpleGraph.Walk.mem_support_iff_exists_mem_edges_of_not_nil hC.not_nil,
      SimpleGraph.Walk.mem_support_iff_exists_mem_edges_of_not_nil hD.not_nil]
    simp only [h]
  · ext a b
    rw [← SimpleGraph.Subgraph.mem_edgeSet, ← SimpleGraph.Subgraph.mem_edgeSet,
      SimpleGraph.Walk.mem_edges_toSubgraph, SimpleGraph.Walk.mem_edges_toSubgraph, h]

/-- If an edge of `H ≤ Γ` is not a bridge of `H`, a simple cycle of `Γ` with its edges in `H` contains
it. -/
theorem exists_cycle_of_not_isBridge {H : SimpleGraph W} (hle : H ≤ Γ) {e : Sym2 W}
    (he : e ∈ H.edgeSet) (hb : ¬ H.IsBridge e) :
    ∃ (u : W) (K : Γ.Walk u u), K.IsCycle ∧ e ∈ K.edges ∧ ∀ f ∈ K.edges, f ∈ H.edgeSet := by
  rw [SimpleGraph.isBridge_iff_forall_cycle_notMem he] at hb
  push Not at hb
  obtain ⟨u, K, hK, heK⟩ := hb
  refine ⟨u, K.mapLe hle, hK.mapLe hle, ?_, fun f hf => ?_⟩
  · rwa [SimpleGraph.Walk.edges_mapLe_eq_edges]
  · rw [SimpleGraph.Walk.edges_mapLe_eq_edges] at hf
    exact K.edges_subset_edgeSet hf

/-- **Properties I and II are equivalent** (`plant-equiv`), p. 290. -/
theorem isPlant_iff_edgeInOneCycle : IsPlant Γ ↔ Γ.Connected ∧ EdgeInOneCycle Γ := by
  classical
  refine and_congr_right fun _ => ⟨fun h u v C D hC hD e heC heD => ?_, fun h u v C D hC hD hne => ?_⟩
  · by_contra hne
    induction e using Sym2.ind with
    | h a b =>
      have hab : a ≠ b := (C.adj_of_mem_edges heC).ne
      refine hab (h C D hC hD hne ?_ ?_) <;>
        simp only [Set.mem_inter_iff, SimpleGraph.Walk.mem_verts_toSubgraph]
      · exact ⟨C.fst_mem_support_of_mem_edges heC, D.fst_mem_support_of_mem_edges heD⟩
      · exact ⟨C.snd_mem_support_of_mem_edges heC, D.snd_mem_support_of_mem_edges heD⟩
  · -- Two distinct cycles have no common edge. If they had two common vertices `x` and `y`, the part `P`
    -- of `C` from `x` to `y` and the part `P'` of `D` from `x` to `y` would contain a cycle with an edge
    -- of `C` and without an edge of the rest of `C`.
    have hdisj : ∀ e ∈ C.edges, e ∉ D.edges := fun e he he' => hne (h C D hC hD e he he')
    rintro x ⟨hxC, hxD⟩ y ⟨hyC, hyD⟩
    rw [SimpleGraph.Walk.mem_verts_toSubgraph] at hxC hxD hyC hyD
    by_contra hxy
    have hC' : (C.rotate x hxC).IsCycle := hC.rotate hxC
    have hyC' : y ∈ (C.rotate x hxC).support := by
      rwa [← SimpleGraph.Walk.mem_verts_toSubgraph, SimpleGraph.Walk.toSubgraph_rotate,
        SimpleGraph.Walk.mem_verts_toSubgraph]
    have hyD' : y ∈ (D.rotate x hxD).support := by
      rwa [← SimpleGraph.Walk.mem_verts_toSubgraph, SimpleGraph.Walk.toSubgraph_rotate,
        SimpleGraph.Walk.mem_verts_toSubgraph]
    have hCe : ∀ e, e ∈ (C.rotate x hxC).edges ↔ e ∈ C.edges := fun e =>
      (C.rotate_edges x hxC).mem_iff
    have hDe : ∀ e, e ∈ (D.rotate x hxD).edges ↔ e ∈ D.edges := fun e =>
      (D.rotate_edges x hxD).mem_iff
    set P := (C.rotate x hxC).takeUntil y hyC' with hP
    set Q := (C.rotate x hxC).dropUntil y hyC' with hQ
    set P' := (D.rotate x hxD).takeUntil y hyD' with hP'
    have hPQ : P.edges ++ Q.edges = (C.rotate x hxC).edges := by
      rw [← SimpleGraph.Walk.edges_append, SimpleGraph.Walk.take_spec]
    have hnodup : (P.edges ++ Q.edges).Nodup := hPQ ▸ hC'.isTrail.edges_nodup
    have hP'D : ∀ e ∈ P'.edges, e ∈ D.edges := fun e he =>
      (hDe e).1 (SimpleGraph.Walk.edges_takeUntil_subset_edges _ _ he)
    have hPC : ∀ e ∈ P.edges, e ∈ C.edges := fun e he =>
      (hCe e).1 (hPQ ▸ List.mem_append_left _ he)
    have hQC : ∀ e ∈ Q.edges, e ∈ C.edges := fun e he =>
      (hCe e).1 (hPQ ▸ List.mem_append_right _ he)
    have hexists : ∀ {a b : W} (p : Γ.Walk a b), a ≠ b → ∃ e, e ∈ p.edges := by
      intro a b p hab
      cases p with
      | nil => exact absurd rfl hab
      | cons h p => exact ⟨_, List.mem_cons_self⟩
    obtain ⟨e, heP⟩ := hexists P hxy
    obtain ⟨f, hfQ⟩ := hexists Q (Ne.symm hxy)
    let H : SimpleGraph W := SimpleGraph.fromEdgeSet {g | g ∈ P.edges ∨ g ∈ P'.edges}
    have hH : ∀ g, g ∈ H.edgeSet ↔ g ∈ P.edges ∨ g ∈ P'.edges := by
      intro g
      rw [SimpleGraph.edgeSet_fromEdgeSet]
      refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
      have hg : g ∈ Γ.edgeSet := h.elim (fun h => P.edges_subset_edgeSet h) (fun h => P'.edges_subset_edgeSet h)
      exact Γ.not_isDiag_of_mem_edgeSet hg
    have hle : H ≤ Γ := by
      rw [← SimpleGraph.edgeSet_subset_edgeSet]
      exact fun g hg => ((hH g).1 hg).elim (fun h => P.edges_subset_edgeSet h)
        (fun h => P'.edges_subset_edgeSet h)
    have hbridge : ¬ H.IsBridge e := by
      induction e using Sym2.ind with
      | h a b =>
        rw [SimpleGraph.isBridge_iff, not_not]
        by_contra hr
        let S : Set W := {z | (H.deleteEdges {s(a, b)}).Reachable a z}
        have hcross : ∀ g ∈ H.edgeSet, Sym2.Crosses S g → g = s(a, b) := by
          rintro g hg ⟨p, hp, q, hq, rfl⟩
          by_contra hne'
          exact hq (hp.trans (SimpleGraph.Adj.reachable
            (SimpleGraph.deleteEdges_adj.2 ⟨hg, hne'⟩)))
        have habS : Sym2.Crosses S s(a, b) := ⟨a, .refl _, b, hr, rfl⟩
        have h1 : P.edges.countP (fun g => Sym2.Crosses S g) = 1 := by
          rw [← List.count_eq_one_of_mem (List.nodup_append.1 hnodup).1 heP, List.count]
          refine List.countP_congr fun g hg => ?_
          simp only [decide_eq_true_eq, beq_iff_eq]
          exact ⟨hcross g ((hH g).2 (Or.inl hg)), fun h => h ▸ habS⟩
        have h2 : P'.edges.countP (fun g => Sym2.Crosses S g) = 0 := by
          rw [List.countP_eq_zero]
          intro g hg
          simp only [decide_eq_true_eq]
          intro hgS
          exact hdisj _ (hPC _ heP) (hcross g ((hH g).2 (Or.inr hg)) hgS ▸ hP'D g hg)
        have h3 := P.even_countP_crosses_iff S
        have h4 := P'.even_countP_crosses_iff S
        rw [h1] at h3
        rw [h2] at h4
        exact absurd (h3.2 (h4.1 (by decide))) (by decide)
    obtain ⟨u', K, hK, heK, hKH⟩ :=
      exists_cycle_of_not_isBridge hle ((hH e).2 (Or.inl heP)) hbridge
    have hKC := h K C hK hC e heK (hPC e heP)
    have hfK : f ∈ K.edges := (mem_edges_iff_of_toSubgraph_eq hKC).2 (hQC f hfQ)
    rcases (hH f).1 (hKH f hfK) with hfP | hfP'
    · exact (List.nodup_append.1 hnodup).2.2 f hfP f hfQ rfl
    · exact hdisj f (hQC f hfQ) (hP'D f hfP')

theorem IsPlant.edgeInOneCycle (hΓ : IsPlant Γ) : EdgeInOneCycle Γ :=
  (isPlant_iff_edgeInOneCycle.1 hΓ).2

/-- A tree is a plant. -/
theorem isPlant_of_isTree (h : Γ.IsTree) : IsPlant Γ :=
  ⟨h.connected, fun _ _ C _ hC => (h.isAcyclic C hC).elim⟩

/-- **Plants generalize trees and cactuses** (`plant-generalizes`), p. 290. The original does not define a
cactus; the definition used here, a connected graph in which each edge belongs to exactly one simple cycle,
is the translation's footnote 2. -/
theorem isPlant_of_isTree_or_cactus (h : Γ.IsTree ∨ Γ.Connected ∧ ∀ e ∈ Γ.edgeSet,
    ∃! H : Γ.Subgraph, ∃ (u : W) (C : Γ.Walk u u), C.IsCycle ∧ e ∈ C.edges ∧ C.toSubgraph = H) :
    IsPlant Γ := by
  rcases h with h | ⟨hc, h⟩
  · exact isPlant_of_isTree h
  · refine isPlant_iff_edgeInOneCycle.2 ⟨hc, fun u v C D hC hD e heC heD => ?_⟩
    exact (h e (C.edges_subset_edgeSet heC)).unique ⟨u, C, hC, heC, rfl⟩ ⟨v, D, hD, heD, rfl⟩

/-! ### The edges of a cut -/

/-- The edges of the cut `(X, Xᶜ)` of a simple graph. -/
def cutEdgeSet (Γ : SimpleGraph W) (X : Set W) : Set (Sym2 W) :=
  {e ∈ Γ.edgeSet | ∃ x ∈ X, ∃ y ∈ Xᶜ, e = s(x, y)}

theorem mem_cutEdgeSet {e : Sym2 W} : e ∈ cutEdgeSet Γ X ↔ e ∈ Γ.edgeSet ∧ Sym2.Crosses X e := Iff.rfl

theorem cutEdgeSet_compl (X : Set W) : cutEdgeSet Γ Xᶜ = cutEdgeSet Γ X := by
  ext e
  rw [mem_cutEdgeSet, mem_cutEdgeSet, Sym2.crosses_compl]

theorem cutEdgeSet_nonempty (hΓ : Γ.Connected) (hX : X.Nonempty) (hXc : Xᶜ.Nonempty) :
    (cutEdgeSet Γ X).Nonempty := by
  obtain ⟨x, hx, y, hy, h⟩ := (SimpleGraph.connected_iff_forall_exists_adj.1 hΓ).2 X hX hXc
  exact ⟨s(x, y), h, x, hx, y, hy, rfl⟩

theorem nonempty_of_mem_cutEdgeSet {e : Sym2 W} (he : e ∈ cutEdgeSet Γ X) :
    X.Nonempty ∧ Xᶜ.Nonempty := by
  obtain ⟨-, x, hx, y, hy, -⟩ := he
  exact ⟨⟨x, hx⟩, ⟨y, hy⟩⟩

/-- In a connected graph the edges of a cut determine it. -/
theorem eq_or_eq_compl_of_cutEdgeSet_eq (hΓ : Γ.Connected) (h : cutEdgeSet Γ X = cutEdgeSet Γ Y) :
    X = Y ∨ X = Yᶜ := by
  let S : Set W := {z | z ∈ X ↔ z ∈ Y}
  by_cases hS : S.Nonempty ∧ Sᶜ.Nonempty
  · obtain ⟨x, hx, y, hy, hxy⟩ := (SimpleGraph.connected_iff_forall_exists_adj.1 hΓ).2 S hS.1 hS.2
    have := Set.ext_iff.1 h s(x, y)
    simp only [mem_cutEdgeSet, SimpleGraph.mem_edgeSet, hxy, true_and, Sym2.crosses_mk] at this
    simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq] at hx hy
    tauto
  · rw [not_and_or, Set.not_nonempty_iff_eq_empty, Set.not_nonempty_iff_eq_empty] at hS
    rcases hS with hS | hS
    · right
      ext z
      have : z ∉ S := hS ▸ Set.notMem_empty z
      simp only [S, Set.mem_ofPred_eq] at this
      simp only [Set.mem_compl_iff]
      tauto
    · left
      ext z
      have : z ∉ Sᶜ := hS ▸ Set.notMem_empty z
      simpa [S] using this

/-- When a cut of a connected graph has one edge, any two vertices on one side are joined by a walk that
does not use it. -/
theorem reachable_of_cutEdgeSet_eq_singleton (hΓ : Γ.Connected) {e : Sym2 W}
    (h : cutEdgeSet Γ X = {e}) {x y : W} (hx : x ∈ X) (hy : y ∈ X) :
    (Γ.deleteEdges {e}).Reachable x y := by
  have he : e ∈ cutEdgeSet Γ X := h ▸ rfl
  obtain ⟨heΓ, a, ha, b, hb, rfl⟩ := he
  have key : ∀ z ∈ X, (Γ.deleteEdges {s(a, b)}).Reachable z a := by
    intro z hz
    by_contra hza
    let S : Set W := {w | (Γ.deleteEdges {s(a, b)}).Reachable z w}
    obtain ⟨p, hp, q, hq, hpq⟩ := (SimpleGraph.connected_iff_forall_exists_adj.1 hΓ).2 S
      ⟨z, .refl z⟩ ⟨a, hza⟩
    have hpqe : s(p, q) = s(a, b) := by
      by_contra hne
      exact hq (hp.trans (SimpleGraph.Adj.reachable (SimpleGraph.deleteEdges_adj.2 ⟨hpq, hne⟩)))
    have hbS : b ∈ S := by
      rcases Sym2.eq_iff.1 hpqe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd hp hza
      · exact hp
    obtain ⟨p', hp', q', hq', hpq'⟩ := hbS.exists_adj_of_mem_of_notMem hz hb
    rw [SimpleGraph.deleteEdges_adj] at hpq'
    exact hpq'.2 (h ▸ ⟨hpq'.1, p', hp', q', hq', rfl⟩ : s(p', q') ∈ ({s(a, b)} : Set _))
  exact (key x hx).trans (key y hy).symm

/-- In a connected graph, a bridge is the only edge of a cut. -/
theorem exists_cutEdgeSet_eq_singleton {e : Sym2 W} (he : e ∈ Γ.edgeSet) (hb : Γ.IsBridge e) :
    ∃ X, cutEdgeSet Γ X = {e} := by
  induction e using Sym2.ind with
  | h a b =>
    refine ⟨{z | (Γ.deleteEdges {s(a, b)}).Reachable a z}, ?_⟩
    ext f
    constructor
    · rintro ⟨hf, p, hp, q, hq, rfl⟩
      by_contra hne
      exact hq (hp.trans (SimpleGraph.Adj.reachable (SimpleGraph.deleteEdges_adj.2 ⟨hf, hne⟩)))
    · rintro rfl
      exact ⟨he, a, .refl a, b, SimpleGraph.isBridge_iff.1 hb, rfl⟩

theorem isBridge_of_not_isCyclicEdge {e : Sym2 W} (he : e ∈ Γ.edgeSet) (hc : ¬ IsCyclicEdge Γ e) :
    Γ.IsBridge e :=
  (SimpleGraph.isBridge_iff_forall_cycle_notMem he).2 fun _ C hC heC => hc ⟨_, C, hC, heC⟩

/-- The one edge of a cut is not cyclic. -/
theorem not_isCyclicEdge_of_cutEdgeSet_eq_singleton {e : Sym2 W} (h : cutEdgeSet Γ X = {e}) :
    ¬ IsCyclicEdge Γ e := by
  rintro ⟨u, C, hC, heC⟩
  have he : e ∈ cutEdgeSet Γ X := h ▸ rfl
  obtain ⟨f, hf, hfe, hfX⟩ := hC.exists_other_crosses heC he.2
  exact hfe (h ▸ ⟨C.edges_subset_edgeSet hf, hfX⟩ : f ∈ ({e} : Set _))

/-! ### The graph `cPlant` -/

theorem graphOn_cPlant (c : ℝ) (F : Set Γ.edgeSet) :
    (cPlant Γ c).graphOn F = SimpleGraph.fromEdgeSet ((↑) '' F) := rfl

theorem cPlant_connected (c : ℝ) : (cPlant Γ c).Connected ↔ Γ.Connected := by
  rw [WeightedGraph.Connected, graphOn_cPlant, Set.image_univ, Subtype.range_coe,
    SimpleGraph.fromEdgeSet_edgeSet]

theorem cPlant_positive (hc : 0 < c) : (cPlant Γ c).Positive := by
  intro e
  simp only [cPlant]
  split_ifs <;> linarith

theorem mem_cutEdges_cPlant {e : Γ.edgeSet} : e ∈ (cPlant Γ c).cutEdges X ↔ e.1 ∈ cutEdgeSet Γ X :=
  ⟨fun h => ⟨e.2, h⟩, fun h => h.2⟩

theorem graphOn_compl_cutEdges_cPlant (c : ℝ) (X : Set W) :
    (cPlant Γ c).graphOn ((cPlant Γ c).cutEdges X)ᶜ = Γ.deleteEdges (cutEdgeSet Γ X) := by
  ext a b
  rw [WeightedGraph.graphOn_adj, SimpleGraph.deleteEdges_adj]
  constructor
  · rintro ⟨⟨e, he, hab⟩, -⟩
    have hab' : e.1 = s(a, b) := hab
    exact ⟨by simpa [hab'] using e.2, fun h => he (mem_cutEdges_cPlant.2 (hab' ▸ h))⟩
  · rintro ⟨h, hn⟩
    exact ⟨⟨⟨s(a, b), h⟩, fun h' => hn (mem_cutEdges_cPlant.1 h'), rfl⟩, h.ne⟩

theorem cPlant_isProperCut_iff (c : ℝ) (hX : X.Nonempty) (hXc : Xᶜ.Nonempty) :
    (cPlant Γ c).IsProperCut X ↔
      (∀ x ∈ X, ∀ y ∈ X, (Γ.deleteEdges (cutEdgeSet Γ X)).Reachable x y) ∧
        ∀ x ∈ Xᶜ, ∀ y ∈ Xᶜ, (Γ.deleteEdges (cutEdgeSet Γ X)).Reachable x y := by
  rw [WeightedGraph.isProperCut_iff_reachable hX hXc, graphOn_compl_cutEdges_cPlant]

/-- A cut with one edge is proper. -/
theorem isProperCut_of_cutEdgeSet_eq_singleton (hΓ : Γ.Connected) (c : ℝ) {e : Sym2 W}
    (h : cutEdgeSet Γ X = {e}) : (cPlant Γ c).IsProperCut X := by
  obtain ⟨hX, hXc⟩ := nonempty_of_mem_cutEdgeSet (h ▸ rfl : e ∈ cutEdgeSet Γ X)
  rw [cPlant_isProperCut_iff c hX hXc, h]
  exact ⟨fun x hx y hy => reachable_of_cutEdgeSet_eq_singleton hΓ h hx hy,
    fun x hx y hy => reachable_of_cutEdgeSet_eq_singleton hΓ ((cutEdgeSet_compl X).trans h) hx hy⟩

/-- A cut whose edges are two edges of a simple cycle is proper. -/
theorem isProperCut_of_cutEdgeSet_eq_pair (hΓ : Γ.Connected) (c : ℝ) {e f : Sym2 W} (hef : e ≠ f)
    (hf : IsCyclicEdge Γ f) (h : cutEdgeSet Γ X = {e, f}) : (cPlant Γ c).IsProperCut X := by
  obtain ⟨hX, hXc⟩ := nonempty_of_mem_cutEdgeSet (h ▸ Set.mem_insert e _ : e ∈ cutEdgeSet Γ X)
  have hfX : f ∈ cutEdgeSet Γ X := h ▸ Or.inr rfl
  have hbridge : ¬ Γ.IsBridge f := by
    obtain ⟨u, C, hC, hfC⟩ := hf
    exact fun hb => hb.notMem_edges_of_isCycle hC hfC
  have hΓ' : (Γ.deleteEdges {f}).Connected :=
    hΓ.preconnected.connected_deleteEdges_of_not_isBridge hbridge
  have h' : cutEdgeSet (Γ.deleteEdges {f}) X = {e} := by
    ext g
    have := Set.ext_iff.1 h g
    simp only [mem_cutEdgeSet, SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff,
      Set.mem_insert_iff] at this ⊢
    constructor
    · rintro ⟨⟨h₁, h₂⟩, h₃⟩
      exact (this.1 ⟨h₁, h₃⟩).resolve_right h₂
    · rintro rfl
      exact ⟨⟨(this.2 (Or.inl rfl)).1, hef⟩, (this.2 (Or.inl rfl)).2⟩
  have hdel : Γ.deleteEdges {e, f} = (Γ.deleteEdges {f}).deleteEdges {e} := by
    rw [SimpleGraph.deleteEdges_deleteEdges, Set.union_comm]
    rfl
  rw [cPlant_isProperCut_iff c hX hXc, h, hdel]
  exact ⟨fun x hx y hy => reachable_of_cutEdgeSet_eq_singleton hΓ' h' hx hy,
    fun x hx y hy => reachable_of_cutEdgeSet_eq_singleton hΓ' ((cutEdgeSet_compl X).trans h') hx hy⟩

/-! ### The proper cuts of a plant -/

/-- Two edges of a proper cut are in a simple cycle that contains no other edge of the cut. -/
theorem exists_cycle_of_isProperCut (hΓ : Γ.Connected) {c : ℝ} (hX : (cPlant Γ c).IsProperCut X)
    {e g : Sym2 W} (he : e ∈ cutEdgeSet Γ X) (hg : g ∈ cutEdgeSet Γ X) (hne : e ≠ g) :
    ∃ (u : W) (K : Γ.Walk u u), K.IsCycle ∧ e ∈ K.edges ∧ g ∈ K.edges ∧
      ∀ f ∈ K.edges, f ∈ cutEdgeSet Γ X → f = e ∨ f = g := by
  obtain ⟨hXn, hXcn⟩ := ((cPlant_connected c).2 hΓ |> fun h => hX.nonempty h)
  rw [cPlant_isProperCut_iff c hXn hXcn] at hX
  have heX := he
  have hgX := hg
  obtain ⟨heΓ, a, ha, b, hb, rfl⟩ := he
  obtain ⟨hgΓ, a', ha', b', hb', rfl⟩ := hg
  set H := Γ.deleteEdges (cutEdgeSet Γ X \ {s(a, b), s(a', b')}) with hH
  have heH : s(a, b) ∈ H.edgeSet := by
    rw [hH, SimpleGraph.edgeSet_deleteEdges]
    exact ⟨heΓ, fun h => h.2 (Or.inl rfl)⟩
  have hle : Γ.deleteEdges (cutEdgeSet Γ X) ≤ H.deleteEdges {s(a, b)} := by
    intro p q hpq
    rw [SimpleGraph.deleteEdges_adj] at hpq
    rw [SimpleGraph.deleteEdges_adj, hH, SimpleGraph.deleteEdges_adj]
    exact ⟨⟨hpq.1, fun h => hpq.2 h.1⟩, fun h => hpq.2 (h ▸ heX)⟩
  have hbridge : ¬ H.IsBridge s(a, b) := by
    rw [SimpleGraph.isBridge_iff, not_not]
    refine ((hX.1 a ha a' ha').mono hle).trans (.trans (SimpleGraph.Adj.reachable ?_)
      ((hX.2 b' hb' b hb).mono hle))
    rw [SimpleGraph.deleteEdges_adj, hH, SimpleGraph.deleteEdges_adj]
    exact ⟨⟨hgΓ, fun h => h.2 (Or.inr rfl)⟩, fun h => hne h.symm⟩
  obtain ⟨u, K, hK, heK, hKH⟩ := exists_cycle_of_not_isBridge (Γ.deleteEdges_le _) heH hbridge
  have honly : ∀ f ∈ K.edges, f ∈ cutEdgeSet Γ X → f = s(a, b) ∨ f = s(a', b') := by
    intro f hf hfX
    have := hKH f hf
    rw [SimpleGraph.edgeSet_deleteEdges] at this
    by_contra hcon
    exact this.2 ⟨hfX, hcon⟩
  obtain ⟨f, hf, hfe, hfX⟩ := hK.exists_other_crosses heK heX.2
  have hfg := (honly f hf ⟨K.edges_subset_edgeSet hf, hfX⟩).resolve_left hfe
  exact ⟨u, K, hK, heK, hfg ▸ hf, honly⟩

/-- **The proper cuts of a plant** (`plant-cuts`), p. 291. They are the one-edge cuts, whose edge is not
cyclic, and the two-edge cuts, whose two edges are in one simple cycle. -/
theorem IsPlant.isProperCut_iff (hΓ : IsPlant Γ) (c : ℝ) (X : Set W) :
    (cPlant Γ c).IsProperCut X ↔
      (∃ e, ¬ IsCyclicEdge Γ e ∧ cutEdgeSet Γ X = {e}) ∨
      (∃ (e f : Sym2 W) (u : W) (C : Γ.Walk u u), e ≠ f ∧ C.IsCycle ∧ e ∈ C.edges ∧ f ∈ C.edges ∧
        cutEdgeSet Γ X = {e, f}) := by
  constructor
  · intro hX
    obtain ⟨hXn, hXcn⟩ := hX.nonempty ((cPlant_connected c).2 hΓ.1)
    obtain ⟨e, he⟩ := cutEdgeSet_nonempty hΓ.1 hXn hXcn
    by_cases h1 : cutEdgeSet Γ X = {e}
    · exact Or.inl ⟨e, not_isCyclicEdge_of_cutEdgeSet_eq_singleton h1, h1⟩
    · right
      obtain ⟨g, hg, hge⟩ : ∃ g ∈ cutEdgeSet Γ X, g ≠ e := by
        by_contra hcon
        push Not at hcon
        exact h1 (Set.eq_singleton_iff_unique_mem.2 ⟨he, hcon⟩)
      obtain ⟨u, K, hK, heK, hgK, honly⟩ := exists_cycle_of_isProperCut hΓ.1 hX he hg hge.symm
      refine ⟨e, g, u, K, hge.symm, hK, heK, hgK, Set.Subset.antisymm (fun f hf => ?_) ?_⟩
      · by_contra hcon
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hcon
        obtain ⟨u', K', hK', heK', hfK', honly'⟩ :=
          exists_cycle_of_isProperCut hΓ.1 hX he hf (Ne.symm hcon.1)
        have hgK' := (mem_edges_iff_of_toSubgraph_eq
          (hΓ.edgeInOneCycle K K' hK hK' e heK heK')).1 hgK
        rcases honly' g hgK' hg with h | h
        · exact hge h
        · exact hcon.2 h.symm
      · rintro f (rfl | rfl)
        · exact he
        · exact hg
  · rintro (⟨e, -, h⟩ | ⟨e, f, u, C, hef, hC, -, hfC, h⟩)
    · exact isProperCut_of_cutEdgeSet_eq_singleton hΓ.1 c h
    · exact isProperCut_of_cutEdgeSet_eq_pair hΓ.1 c hef ⟨u, C, hC, hfC⟩ h

/-- In a connected graph, at most one cut has given edges. -/
theorem sym2_eq_of_cutEdgeSet_eq (hΓ : Γ.Connected) (h : cutEdgeSet Γ X = cutEdgeSet Γ Y) :
    s(X, Xᶜ) = s(Y, Yᶜ) := by
  rcases eq_or_eq_compl_of_cutEdgeSet_eq hΓ h with rfl | rfl
  · rfl
  · rw [compl_compl, Sym2.eq_swap]

/-- **Each non-cyclic edge of a plant is the edge of one proper cut** (`plant-cuts-one`), p. 291. -/
theorem IsPlant.existsUnique_cut_one (hΓ : IsPlant Γ) (c : ℝ) {e : Sym2 W}
    (he : e ∈ Γ.edgeSet) (hc : ¬ IsCyclicEdge Γ e) :
    ∃! R, R ∈ (cPlant Γ c).properCuts ∧ ∃ X, R = s(X, Xᶜ) ∧ cutEdgeSet Γ X = {e} := by
  obtain ⟨X, hX⟩ := exists_cutEdgeSet_eq_singleton he (isBridge_of_not_isCyclicEdge he hc)
  refine ⟨s(X, Xᶜ), ⟨⟨X, isProperCut_of_cutEdgeSet_eq_singleton hΓ.1 c hX, rfl⟩, X, rfl, hX⟩, ?_⟩
  rintro _ ⟨-, Y, rfl, hY⟩
  exact sym2_eq_of_cutEdgeSet_eq hΓ.1 (hY.trans hX.symm)

/-- **Each pair of edges of a simple cycle of a plant is the set of edges of one proper cut**
(`plant-cuts-two`), p. 291. -/
theorem IsPlant.existsUnique_cut_two (hΓ : IsPlant Γ) (c : ℝ) {u : W} {C : Γ.Walk u u}
    (hC : C.IsCycle) {e f : Sym2 W} (he : e ∈ C.edges) (hf : f ∈ C.edges) (hef : e ≠ f) :
    ∃! R, R ∈ (cPlant Γ c).properCuts ∧ ∃ X, R = s(X, Xᶜ) ∧ cutEdgeSet Γ X = {e, f} := by
  have he' : e ∈ (Γ.deleteEdges {f}).edgeSet := by
    rw [SimpleGraph.edgeSet_deleteEdges]
    exact ⟨C.edges_subset_edgeSet he, hef⟩
  have hbridge : (Γ.deleteEdges {f}).IsBridge e := by
    by_contra hb
    obtain ⟨v, K, hK, heK, hKf⟩ := exists_cycle_of_not_isBridge (Γ.deleteEdges_le {f}) he' hb
    have hfK := (mem_edges_iff_of_toSubgraph_eq (hΓ.edgeInOneCycle C K hC hK e he heK)).1 hf
    have := hKf f hfK
    rw [SimpleGraph.edgeSet_deleteEdges] at this
    exact this.2 rfl
  obtain ⟨X, hX⟩ := exists_cutEdgeSet_eq_singleton he' hbridge
  have heX : e ∈ cutEdgeSet (Γ.deleteEdges {f}) X := hX ▸ rfl
  have hX' : cutEdgeSet Γ X = {e, f} := by
    refine Set.Subset.antisymm (fun g hg => ?_) ?_
    · by_cases hgf : g = f
      · exact Or.inr hgf
      · left
        have : g ∈ cutEdgeSet (Γ.deleteEdges {f}) X := by
          refine ⟨?_, hg.2⟩
          rw [SimpleGraph.edgeSet_deleteEdges]
          exact ⟨hg.1, hgf⟩
        rwa [hX] at this
    · obtain ⟨g, hg, hge, hgX⟩ := hC.exists_other_crosses he heX.2
      have hgf : g = f := by
        by_contra hgf
        have : g ∈ cutEdgeSet (Γ.deleteEdges {f}) X := by
          refine ⟨?_, hgX⟩
          rw [SimpleGraph.edgeSet_deleteEdges]
          exact ⟨C.edges_subset_edgeSet hg, hgf⟩
        rw [hX] at this
        exact hge this
      rintro _ (rfl | rfl)
      · exact ⟨C.edges_subset_edgeSet he, heX.2⟩
      · exact ⟨C.edges_subset_edgeSet hf, hgf ▸ hgX⟩
  refine ⟨s(X, Xᶜ), ⟨⟨X, isProperCut_of_cutEdgeSet_eq_pair hΓ.1 c hef ⟨u, C, hC, hf⟩ hX', rfl⟩,
    X, rfl, hX'⟩, ?_⟩
  rintro _ ⟨-, Y, rfl, hY⟩
  exact sym2_eq_of_cutEdgeSet_eq hΓ.1 (hY.trans hX'.symm)

/-! ### The minimum cuts of a `c`-plant -/

/-- The weight of a proper cut of a `c`-plant is `c`. -/
theorem IsPlant.cutWeight_of_isProperCut (hΓ : IsPlant Γ) (hX : (cPlant Γ c).IsProperCut X) :
    (cPlant Γ c).cutWeight X = c := by
  rw [WeightedGraph.cutWeight, WeightedGraph.between]
  change ∑ᶠ e ∈ (cPlant Γ c).cutEdges X, _ = _
  rcases (hΓ.isProperCut_iff c X).1 hX with ⟨e, he, h⟩ | ⟨e, f, u, C, hef, hC, he, hf, h⟩
  · have heX : e ∈ cutEdgeSet Γ X := h ▸ rfl
    have : (cPlant Γ c).cutEdges X = {⟨e, heX.1⟩} := by
      ext g
      rw [mem_cutEdges_cPlant, h, Set.mem_singleton_iff, Set.mem_singleton_iff, Subtype.ext_iff]
    rw [this, finsum_mem_singleton]
    simp [cPlant, he]
  · have heX : e ∈ cutEdgeSet Γ X := h ▸ Or.inl rfl
    have hfX : f ∈ cutEdgeSet Γ X := h ▸ Or.inr rfl
    have : (cPlant Γ c).cutEdges X = {⟨e, heX.1⟩, ⟨f, hfX.1⟩} := by
      ext g
      rw [mem_cutEdges_cPlant, h]
      simp [Subtype.ext_iff]
    rw [this, finsum_mem_pair (by simpa [Subtype.ext_iff] using hef)]
    have he' : IsCyclicEdge Γ e := ⟨u, C, hC, he⟩
    have hf' : IsCyclicEdge Γ f := ⟨u, C, hC, hf⟩
    simp [cPlant, he', hf']

variable [Finite W]

/-- Every minimum cut of a `c`-plant has the weight `c`. -/
theorem IsPlant.cutWeight_eq (hΓ : IsPlant Γ) (hc : 0 < c) (hX : (cPlant Γ c).IsMinCut X) :
    (cPlant Γ c).cutWeight X = c :=
  hΓ.cutWeight_of_isProperCut
    (hX.isProperCut ((cPlant_connected c).2 hΓ.1) (cPlant_positive hc))

/-- **The least weight of a cut of a `c`-plant is `c`** (`plant-min-weight`), p. 291. -/
theorem IsPlant.minWeight_eq [Nontrivial W] (hΓ : IsPlant Γ) (hc : 0 < c) :
    (cPlant Γ c).minWeight = c := by
  obtain ⟨X, hX⟩ := (cPlant Γ c).exists_isMinCut
  rw [← hX.cutWeight_eq, hΓ.cutWeight_eq hc hX]

theorem IsPlant.isMinCut_iff (hΓ : IsPlant Γ) (hc : 0 < c) :
    (cPlant Γ c).IsMinCut X ↔ (cPlant Γ c).IsProperCut X := by
  have hconn := (cPlant_connected (Γ := Γ) c).2 hΓ.1
  refine ⟨fun h => h.isProperCut hconn (cPlant_positive hc), fun h => ?_⟩
  obtain ⟨hX, hXc⟩ := h.nonempty hconn
  have : Nontrivial W := by
    obtain ⟨a, ha⟩ := hX
    obtain ⟨b, hb⟩ := hXc
    exact ⟨a, b, fun h => hb (h ▸ ha)⟩
  exact WeightedGraph.isMinCut_iff.2
    ⟨hX, hXc, (hΓ.cutWeight_of_isProperCut h).trans (hΓ.minWeight_eq hc).symm⟩

/-- **The minimum cuts of a `c`-plant** (`plant-min`), p. 291: they are its proper cuts. -/
theorem IsPlant.minCuts_eq (hΓ : IsPlant Γ) (hc : 0 < c) :
    (cPlant Γ c).minCuts = (cPlant Γ c).properCuts := by
  simp only [WeightedGraph.minCuts, WeightedGraph.properCuts, hΓ.isMinCut_iff hc]

end Dinitz1976
