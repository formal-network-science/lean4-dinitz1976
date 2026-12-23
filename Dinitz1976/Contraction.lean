module

public import Dinitz1976.Plants

/-! # Contracting the edges that lie on no simple cycle

`contract Γ F` is the graph obtained from `Γ` by contracting the edges of a set `F`: its vertices are the
classes of the vertices of `Γ` that walks along edges of `F` join, and two classes are adjacent when an
edge of `Γ` joins them.

* `cutEdgeSet_contract`: the edges of a cut of `contract Γ F` are the images of those of the cut of `Γ`
  that the preimage of its side gives.
* `isProperCut_contract_iff`: a cut of `contract Γ F` is proper exactly when the cut of `Γ` that the
  preimage of its side gives is.
* `isPlant_contract`: contracting edges that lie on no simple cycle keeps a plant a plant.
* `isCyclicEdge_contract`: an edge on a simple cycle stays on a simple cycle. -/

@[expose] public section

universe u

namespace SimpleGraph.Walk

variable {W : Type u} {Γ : SimpleGraph W}

/-- A walk between the two sides of `X` has an edge that crosses `X`. -/
theorem exists_mem_edges_crosses {a b : W} (p : Γ.Walk a b) {X : Set W} (h : ¬ (a ∈ X ↔ b ∈ X)) :
    ∃ d ∈ p.edges, Sym2.Crosses X d := by
  by_cases ha : a ∈ X
  · obtain ⟨d, hd, h₁, h₂⟩ := p.exists_boundary_dart X ha fun hb => h ⟨fun _ => hb, fun _ => ha⟩
    exact ⟨d.edge, edge_mem_edges_of_mem_darts hd, d.fst, h₁, d.snd, h₂, rfl⟩
  · obtain ⟨d, hd, h₁, h₂⟩ := p.exists_boundary_dart Xᶜ ha fun hb =>
      h ⟨fun ha' => absurd ha' ha, fun hb' => absurd hb' hb⟩
    exact ⟨d.edge, edge_mem_edges_of_mem_darts hd,
      Sym2.crosses_compl.1 ⟨d.fst, h₁, d.snd, h₂, rfl⟩⟩

/-- A closed walk through a vertex on each side of `X` has an edge that crosses `X`. -/
theorem exists_mem_edges_crosses_of_mem_support {u : W} (C : Γ.Walk u u) {X : Set W} {x y : W}
    (hx : x ∈ C.support) (hy : y ∈ C.support) (h : ¬ (x ∈ X ↔ y ∈ X)) :
    ∃ d ∈ C.edges, Sym2.Crosses X d := by
  classical
  by_cases hux : u ∈ X ↔ x ∈ X
  · obtain ⟨d, hd, hdX⟩ := (C.takeUntil y hy).exists_mem_edges_crosses (X := X)
      fun h' => h (hux.symm.trans h')
    exact ⟨d, C.edges_takeUntil_subset_edges hy hd, hdX⟩
  · obtain ⟨d, hd, hdX⟩ := (C.takeUntil x hx).exists_mem_edges_crosses hux
    exact ⟨d, C.edges_takeUntil_subset_edges hx hd, hdX⟩

/-- A vertex of a simple cycle has two neighbors on it. -/
theorem IsCycle.exists_pair {u w : W} {C : Γ.Walk u u} (hC : C.IsCycle) (hw : w ∈ C.support) :
    ∃ a b, a ≠ b ∧ s(w, a) ∈ C.edges ∧ s(w, b) ∈ C.edges := by
  obtain ⟨a, b, hab, hs⟩ := Set.ncard_eq_two.1 (hC.ncard_neighborSet_toSubgraph_eq_two hw)
  have ha : a ∈ C.toSubgraph.neighborSet w := hs ▸ Set.mem_insert a {b}
  have hb : b ∈ C.toSubgraph.neighborSet w := hs ▸ Set.mem_insert_of_mem a rfl
  exact ⟨a, b, hab, adj_toSubgraph_iff_mem_edges.1 ha, adj_toSubgraph_iff_mem_edges.1 hb⟩

/-- A vertex of a simple cycle has only two neighbors on it. -/
theorem IsCycle.eq_or_eq_of_mem_edges {u w a b z : W} {C : Γ.Walk u u} (hC : C.IsCycle)
    (ha : s(w, a) ∈ C.edges) (hb : s(w, b) ∈ C.edges) (hab : a ≠ b) (hz : s(w, z) ∈ C.edges) :
    z = a ∨ z = b := by
  obtain ⟨a', b', -, hs⟩ := Set.ncard_eq_two.1
    (hC.ncard_neighborSet_toSubgraph_eq_two (C.fst_mem_support_of_mem_edges ha))
  have hmem : ∀ z, s(w, z) ∈ C.edges → z = a' ∨ z = b' := fun z hz => by
    have hz' : z ∈ C.toSubgraph.neighborSet w := adj_toSubgraph_iff_mem_edges.2 hz
    rw [hs] at hz'
    simpa using hz'
  rcases hmem a ha with h₁ | h₁ <;> rcases hmem b hb with h₂ | h₂ <;>
    rcases hmem z hz with h₃ | h₃ <;>
    first
    | exact absurd (h₁.trans h₂.symm) hab
    | exact Or.inl (h₃.trans h₁.symm)
    | exact Or.inr (h₃.trans h₂.symm)

end SimpleGraph.Walk

namespace Dinitz1976

variable {W : Type u} {Γ : SimpleGraph W} {F : Set (Sym2 W)}

/-- The class of a vertex in the graph obtained by contracting the edges of `F`. -/
abbrev contractMk (F : Set (Sym2 W)) : W → (SimpleGraph.fromEdgeSet F).ConnectedComponent :=
  (SimpleGraph.fromEdgeSet F).connectedComponentMk

/-- The graph obtained from `Γ` by contracting the edges of `F`: its vertices are the classes of the
vertices of `Γ` that walks along edges of `F` join, and two classes are adjacent when an edge of `Γ`
joins them. -/
def contract (Γ : SimpleGraph W) (F : Set (Sym2 W)) :
    SimpleGraph (SimpleGraph.fromEdgeSet F).ConnectedComponent :=
  SimpleGraph.fromRel fun a b => ∃ x y, Γ.Adj x y ∧ contractMk F x = a ∧ contractMk F y = b

theorem contract_adj {a b : (SimpleGraph.fromEdgeSet F).ConnectedComponent} :
    (contract Γ F).Adj a b ↔
      a ≠ b ∧ ∃ x y, Γ.Adj x y ∧ contractMk F x = a ∧ contractMk F y = b := by
  rw [contract, SimpleGraph.fromRel_adj]
  refine and_congr_right fun _ => ⟨?_, Or.inl⟩
  rintro (h | ⟨x, y, h, rfl, rfl⟩)
  · exact h
  · exact ⟨y, x, h.symm, rfl, rfl⟩

theorem contractMk_eq_iff {x y : W} :
    contractMk F x = contractMk F y ↔ (SimpleGraph.fromEdgeSet F).Reachable x y :=
  SimpleGraph.ConnectedComponent.eq

theorem contractMk_surjective : Function.Surjective (contractMk F) := fun a =>
  SimpleGraph.ConnectedComponent.ind (fun v => ⟨v, rfl⟩) a

theorem contractMk_eq_of_mem {x y : W} (h : s(x, y) ∈ F) : contractMk F x = contractMk F y := by
  by_cases hxy : x = y
  · rw [hxy]
  · exact contractMk_eq_iff.2 ((SimpleGraph.fromEdgeSet_adj _).2 ⟨h, hxy⟩).reachable

theorem contract_adj_mk {x y : W} (h : Γ.Adj x y) (hne : contractMk F x ≠ contractMk F y) :
    (contract Γ F).Adj (contractMk F x) (contractMk F y) :=
  contract_adj.2 ⟨hne, x, y, h, rfl, rfl⟩

/-- An edge of the contraction comes from an edge of `Γ` that is not contracted. -/
theorem exists_lift {e : Sym2 (SimpleGraph.fromEdgeSet F).ConnectedComponent}
    (he : e ∈ (contract Γ F).edgeSet) :
    ∃ x y, Γ.Adj x y ∧ s(x, y) ∉ F ∧ Sym2.map (contractMk F) s(x, y) = e := by
  induction e using Sym2.ind with
  | h a b =>
    obtain ⟨hne, x, y, hxy, rfl, rfl⟩ := contract_adj.1 he
    exact ⟨x, y, hxy, fun hF => hne (contractMk_eq_of_mem hF), rfl⟩

/-- A set that no edge of `F` crosses is a union of classes. -/
theorem mem_iff_of_contractMk_eq {X : Set W} (hX : ∀ e ∈ F, ¬ Sym2.Crosses X e) {x y : W}
    (h : contractMk F x = contractMk F y) : x ∈ X ↔ y ∈ X := by
  rw [contractMk_eq_iff] at h
  have key : ∀ {a b : W}, (SimpleGraph.fromEdgeSet F).Reachable a b → a ∈ X → b ∉ X → False := by
    intro a b hr ha hb
    obtain ⟨p, hp, q, hq, hpq⟩ := hr.exists_adj_of_mem_of_notMem ha hb
    rw [SimpleGraph.fromEdgeSet_adj] at hpq
    exact hX _ hpq.1 (Sym2.crosses_mk.2 fun h => hq (h.1 hp))
  by_contra hne
  by_cases hx : x ∈ X
  · exact key h hx fun hy => hne ⟨fun _ => hy, fun _ => hx⟩
  · exact key h.symm (by tauto) hx

theorem preimage_image_contractMk {X : Set W} (hX : ∀ e ∈ F, ¬ Sym2.Crosses X e) :
    contractMk F ⁻¹' (contractMk F '' X) = X := by
  ext z
  constructor
  · rintro ⟨x, hx, hxz⟩
    exact (mem_iff_of_contractMk_eq hX hxz).1 hx
  · exact fun hz => ⟨z, hz, rfl⟩

/-- No edge of `F` crosses the preimage of a set of classes. -/
theorem not_crosses_preimage (X : Set (SimpleGraph.fromEdgeSet F).ConnectedComponent) :
    ∀ e ∈ F, ¬ Sym2.Crosses (contractMk F ⁻¹' X) e := by
  intro e he
  induction e using Sym2.ind with
  | h x y =>
    rw [Sym2.crosses_mk, not_not]
    change contractMk F x ∈ X ↔ contractMk F y ∈ X
    rw [contractMk_eq_of_mem he]

/-- **The cuts of the contraction**: the edges of a cut of `contract Γ F` are the images of those of the
cut of `Γ` that the preimage of its side gives. -/
theorem cutEdgeSet_contract (X : Set (SimpleGraph.fromEdgeSet F).ConnectedComponent) :
    cutEdgeSet (contract Γ F) X = Sym2.map (contractMk F) '' cutEdgeSet Γ (contractMk F ⁻¹' X) := by
  ext e
  constructor
  · rintro ⟨he, a, ha, b, hb, rfl⟩
    obtain ⟨-, x, y, hxy, rfl, rfl⟩ := contract_adj.1 he
    exact ⟨s(x, y), ⟨hxy, x, ha, y, hb, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨hxy, x, hx, y, hy, rfl⟩, rfl⟩
    refine ⟨contract_adj_mk hxy fun h => hy (show contractMk F y ∈ X from h ▸ hx),
      contractMk F x, hx, contractMk F y, hy, rfl⟩

/-- The cut of the contraction that a cut of `Γ` crossed by no edge of `F` gives. -/
theorem cutEdgeSet_contract_image {X : Set W} (hX : ∀ e ∈ F, ¬ Sym2.Crosses X e) :
    cutEdgeSet (contract Γ F) (contractMk F '' X) = Sym2.map (contractMk F) '' cutEdgeSet Γ X := by
  rw [cutEdgeSet_contract, preimage_image_contractMk hX]

theorem contract_connected (hΓ : Γ.Connected) : (contract Γ F).Connected := by
  rw [SimpleGraph.connected_iff_forall_exists_adj] at hΓ ⊢
  obtain ⟨⟨w⟩, h⟩ := hΓ
  refine ⟨⟨contractMk F w⟩, fun X ⟨a, ha⟩ ⟨b, hb⟩ => ?_⟩
  obtain ⟨x, rfl⟩ := contractMk_surjective a
  obtain ⟨y, rfl⟩ := contractMk_surjective b
  obtain ⟨p, hp, q, hq, hpq⟩ := h (contractMk F ⁻¹' X) ⟨x, ha⟩ ⟨y, hb⟩
  exact ⟨_, hp, _, hq, contract_adj_mk hpq fun h' => hq (show contractMk F q ∈ X from h' ▸ hp)⟩

/-! ### The proper cuts of the contraction -/

section Proper

variable (hFΓ : F ⊆ Γ.edgeSet)
include hFΓ

theorem reachable_contract_iff (X : Set (SimpleGraph.fromEdgeSet F).ConnectedComponent) (x y : W) :
    ((contract Γ F).deleteEdges (cutEdgeSet (contract Γ F) X)).Reachable (contractMk F x)
        (contractMk F y) ↔
      (Γ.deleteEdges (cutEdgeSet Γ (contractMk F ⁻¹' X))).Reachable x y := by
  -- An edge crosses the preimage of `X` exactly when its image crosses `X`.
  have hcross : ∀ a b : W, Sym2.Crosses (contractMk F ⁻¹' X) s(a, b) ↔
      Sym2.Crosses X s(contractMk F a, contractMk F b) := fun a b => by
    rw [Sym2.crosses_mk, Sym2.crosses_mk]
    rfl
  -- The classes are joined in `Γ` without the edges of the cut.
  have hclass : ∀ a b : W, contractMk F a = contractMk F b →
      (Γ.deleteEdges (cutEdgeSet Γ (contractMk F ⁻¹' X))).Reachable a b := by
    intro a b hab
    refine (contractMk_eq_iff.1 hab).mono fun p q hpq => ?_
    rw [SimpleGraph.fromEdgeSet_adj] at hpq
    rw [SimpleGraph.deleteEdges_adj]
    exact ⟨hFΓ hpq.1, fun h => not_crosses_preimage X _ hpq.1 h.2⟩
  constructor
  · have key : ∀ {c d : (SimpleGraph.fromEdgeSet F).ConnectedComponent}
        (p : ((contract Γ F).deleteEdges (cutEdgeSet (contract Γ F) X)).Walk c d) (a b : W),
        contractMk F a = c → contractMk F b = d →
          (Γ.deleteEdges (cutEdgeSet Γ (contractMk F ⁻¹' X))).Reachable a b := by
      intro c d p
      induction p with
      | nil => exact fun a b ha hb => hclass a b (ha.trans hb.symm)
      | cons h p ih =>
        intro a b ha hb
        rw [SimpleGraph.deleteEdges_adj] at h
        obtain ⟨-, x, y, hxy, rfl, rfl⟩ := contract_adj.1 h.1
        have hxy' : (Γ.deleteEdges (cutEdgeSet Γ (contractMk F ⁻¹' X))).Adj x y := by
          rw [SimpleGraph.deleteEdges_adj]
          exact ⟨hxy, fun hc => h.2 ⟨h.1, (hcross x y).1 hc.2⟩⟩
        exact (hclass a x ha).trans (hxy'.reachable.trans (ih y b rfl hb))
    rintro ⟨p⟩
    exact key p x y rfl rfl
  · rintro ⟨p⟩
    induction p with
    | nil => rfl
    | cons h p ih =>
      rename_i a b _
      rw [SimpleGraph.deleteEdges_adj] at h
      by_cases hab : contractMk F a = contractMk F b
      · rw [hab]
        exact ih
      · refine SimpleGraph.Adj.reachable ?_ |>.trans ih
        rw [SimpleGraph.deleteEdges_adj]
        exact ⟨contract_adj_mk h.1 hab, fun hc => h.2 ⟨h.1, (hcross a b).2 hc.2⟩⟩

/-- **The proper cuts of the contraction**: a cut of `contract Γ F` is proper exactly when the cut of
`Γ` that the preimage of its side gives is. -/
theorem isProperCut_contract_iff (hΓ : Γ.Connected) (c : ℝ)
    (X : Set (SimpleGraph.fromEdgeSet F).ConnectedComponent) :
    (cPlant (contract Γ F) c).IsProperCut X ↔ (cPlant Γ c).IsProperCut (contractMk F ⁻¹' X) := by
  have hne : ∀ Y : Set (SimpleGraph.fromEdgeSet F).ConnectedComponent,
      (contractMk F ⁻¹' Y).Nonempty ↔ Y.Nonempty := fun Y =>
    ⟨fun ⟨x, hx⟩ => ⟨_, hx⟩, fun ⟨a, ha⟩ => by
      obtain ⟨x, rfl⟩ := contractMk_surjective a
      exact ⟨x, ha⟩⟩
  have hconn := (cPlant_connected (Γ := Γ) c).2 hΓ
  have hconn' := (cPlant_connected (Γ := contract Γ F) c).2 (contract_connected hΓ)
  have key : ∀ Y : Set (SimpleGraph.fromEdgeSet F).ConnectedComponent,
      (∀ a ∈ Y, ∀ b ∈ Y,
        ((contract Γ F).deleteEdges (cutEdgeSet (contract Γ F) X)).Reachable a b) ↔
      ∀ x ∈ contractMk F ⁻¹' Y, ∀ y ∈ contractMk F ⁻¹' Y,
        (Γ.deleteEdges (cutEdgeSet Γ (contractMk F ⁻¹' X))).Reachable x y := fun Y => by
    constructor
    · intro h x hx y hy
      exact (reachable_contract_iff hFΓ X x y).1 (h _ hx _ hy)
    · intro h a ha b hb
      obtain ⟨x, rfl⟩ := contractMk_surjective a
      obtain ⟨y, rfl⟩ := contractMk_surjective b
      exact (reachable_contract_iff hFΓ X x y).2 (h x ha y hb)
  constructor
  · intro h
    obtain ⟨h₁, h₂⟩ := h.nonempty hconn'
    rw [cPlant_isProperCut_iff c h₁ h₂, key, key] at h
    rw [cPlant_isProperCut_iff c ((hne X).2 h₁) ((hne Xᶜ).2 h₂)]
    exact h
  · intro h
    obtain ⟨h₁, h₂⟩ := h.nonempty hconn
    rw [cPlant_isProperCut_iff c ((hne X).1 h₁) ((hne Xᶜ).1 h₂), key, key]
    rw [cPlant_isProperCut_iff c h₁ h₂] at h
    exact h

/-- The proper cuts of the contraction give the proper cuts of `Γ` that no edge of `F` crosses. -/
theorem image_pullCut_contractMk_properCuts (hΓ : Γ.Connected) (c : ℝ) :
    pullCut (contractMk F) '' (cPlant (contract Γ F) c).properCuts =
      {R | ∃ X, (cPlant Γ c).IsProperCut X ∧ (∀ e ∈ F, ¬ Sym2.Crosses X e) ∧ R = s(X, Xᶜ)} := by
  ext R
  constructor
  · rintro ⟨_, ⟨X, hX, rfl⟩, rfl⟩
    exact ⟨_, (isProperCut_contract_iff hFΓ hΓ c X).1 hX, not_crosses_preimage X, rfl⟩
  · rintro ⟨X, hX, hXF, rfl⟩
    refine ⟨s(contractMk F '' X, (contractMk F '' X)ᶜ), ⟨_, ?_, rfl⟩, ?_⟩
    · rw [isProperCut_contract_iff hFΓ hΓ c, preimage_image_contractMk hXF]
      exact hX
    · simp only [pullCut, Sym2.map_mk, Set.preimage_compl, preimage_image_contractMk hXF]

end Proper

theorem pullCut_contractMk_injective : Function.Injective (pullCut (contractMk F)) :=
  Sym2.map.injective (Set.preimage_injective.2 contractMk_surjective)

/-- A connected graph is a plant when any two edges of a simple cycle are the edges of a cut: another
simple cycle through one of them crosses this cut, so that it contains the other. -/
theorem isPlant_of_forall_cutEdgeSet (hΓ : Γ.Connected)
    (h : ∀ ⦃u : W⦄ (C : Γ.Walk u u), C.IsCycle → ∀ e ∈ C.edges, ∀ f ∈ C.edges, e ≠ f →
      ∃ X, cutEdgeSet Γ X = {e, f}) : IsPlant Γ := by
  refine isPlant_iff_edgeInOneCycle.2 ⟨hΓ, fun u v C D hC hD e heC heD => ?_⟩
  have key : ∀ ⦃u v : W⦄ (C : Γ.Walk u u) (D : Γ.Walk v v), C.IsCycle → D.IsCycle →
      e ∈ C.edges → e ∈ D.edges → ∀ f ∈ C.edges, f ∈ D.edges := by
    intro u v C D hC hD heC heD f hf
    by_cases hfe : f = e
    · exact hfe ▸ heD
    obtain ⟨X, hX⟩ := h C hC e heC f hf (Ne.symm hfe)
    have heX : e ∈ cutEdgeSet Γ X := hX ▸ Or.inl rfl
    obtain ⟨g, hg, hge, hgX⟩ := hD.exists_other_crosses heD heX.2
    have hgX' : g ∈ cutEdgeSet Γ X := ⟨D.edges_subset_edgeSet hg, hgX⟩
    rw [hX, Set.mem_insert_iff, Set.mem_singleton_iff] at hgX'
    rcases hgX' with h' | h'
    · exact absurd h' hge
    · exact h' ▸ hg
  exact toSubgraph_eq_of_edges hC hD fun f => ⟨key C D hC hD heC heD f, key D C hD hC heD heC f⟩

/-! ### Contracting edges that lie on no simple cycle -/

section Acyclic

variable (hFΓ : F ⊆ Γ.edgeSet) (hF : ∀ e ∈ F, ¬ IsCyclicEdge Γ e)
include hFΓ hF

/-- Two distinct vertices of a simple cycle are in different classes when no edge of `F` lies on a
simple cycle: a path of edges of `F` between them would cross the cut of its first edge twice, once
on the way back to the side of the cycle. -/
theorem contractMk_injOn_support {u : W} {K : Γ.Walk u u} (hK : K.IsCycle) {x y : W}
    (hx : x ∈ K.support) (hy : y ∈ K.support) (h : contractMk F x = contractMk F y) : x = y := by
  classical
  by_contra hxy
  obtain ⟨P⟩ := contractMk_eq_iff.1 h
  obtain ⟨P, hP⟩ : ∃ P : (SimpleGraph.fromEdgeSet F).Walk x y, P.IsPath := ⟨_, P.bypass_isPath⟩
  cases P with
  | nil => exact hxy rfl
  | @cons _ p₁ _ hadj Q =>
    rw [SimpleGraph.Walk.cons_isPath_iff] at hP
    have hdF := ((SimpleGraph.fromEdgeSet_adj _).1 hadj).1
    obtain ⟨X, hX⟩ := exists_cutEdgeSet_eq_singleton (hFΓ hdF)
      (isBridge_of_not_isCyclicEdge (hFΓ hdF) (hF _ hdF))
    have hdX : s(x, p₁) ∈ cutEdgeSet Γ X := hX ▸ rfl
    -- The cycle is on one side of the cut.
    have hside : ∀ z ∈ K.support, (z ∈ X ↔ x ∈ X) := by
      intro z hz
      by_contra hne
      obtain ⟨g, hg, hgX⟩ := K.exists_mem_edges_crosses_of_mem_support hz hx hne
      have hg' : g ∈ cutEdgeSet Γ X := ⟨K.edges_subset_edgeSet hg, hgX⟩
      rw [hX, Set.mem_singleton_iff] at hg'
      exact hF _ hdF ⟨u, K, hK, hg' ▸ hg⟩
    -- The rest of the path goes back from the other side.
    have hle : SimpleGraph.fromEdgeSet F ≤ Γ := fun a b hab =>
      hFΓ ((SimpleGraph.fromEdgeSet_adj _).1 hab).1
    have hcross : ¬ (p₁ ∈ X ↔ y ∈ X) := by
      rw [hside y hy]
      have := Sym2.crosses_mk.1 hdX.2
      tauto
    obtain ⟨g, hg, hgX⟩ := (Q.mapLe hle).exists_mem_edges_crosses hcross
    have hg' : g ∈ cutEdgeSet Γ X := ⟨(Q.mapLe hle).edges_subset_edgeSet hg, hgX⟩
    rw [hX, Set.mem_singleton_iff] at hg'
    rw [SimpleGraph.Walk.edges_mapLe_eq_edges, hg'] at hg
    exact hP.2 (Q.fst_mem_support_of_mem_edges hg)

/-- **An edge on a simple cycle stays on a simple cycle** when no contracted edge lies on one: the cut
of a contracted edge that lies on no cycle would give a cut of `Γ` that the cycle crosses once. -/
theorem isCyclicEdge_contract {x y : W} (h : IsCyclicEdge Γ s(x, y)) :
    IsCyclicEdge (contract Γ F) s(contractMk F x, contractMk F y) := by
  obtain ⟨u, K, hK, hxyK⟩ := h
  have hinj := fun {a b : W} => contractMk_injOn_support hFΓ hF hK (x := a) (y := b)
  have hne : contractMk F x ≠ contractMk F y := fun he =>
    (K.adj_of_mem_edges hxyK).ne (hinj (K.fst_mem_support_of_mem_edges hxyK)
      (K.snd_mem_support_of_mem_edges hxyK) he)
  have he : s(contractMk F x, contractMk F y) ∈ (contract Γ F).edgeSet :=
    contract_adj_mk (K.adj_of_mem_edges hxyK) hne
  by_contra hnc
  obtain ⟨X, hX⟩ := exists_cutEdgeSet_eq_singleton he (isBridge_of_not_isCyclicEdge he hnc)
  have heX : s(contractMk F x, contractMk F y) ∈ cutEdgeSet (contract Γ F) X := hX ▸ rfl
  have hc : Sym2.Crosses X s(contractMk F x, contractMk F y) := heX.2
  have hxyX : Sym2.Crosses (contractMk F ⁻¹' X) s(x, y) := by
    have hc' := Sym2.crosses_mk.1 hc
    rw [Sym2.crosses_mk]
    exact hc'
  obtain ⟨g, hg, hge, hgX⟩ := hK.exists_other_crosses hxyK hxyX
  have hg' : Sym2.map (contractMk F) g ∈ cutEdgeSet (contract Γ F) X := by
    rw [cutEdgeSet_contract]
    exact ⟨g, ⟨K.edges_subset_edgeSet hg, hgX⟩, rfl⟩
  rw [hX, Set.mem_singleton_iff] at hg'
  induction g using Sym2.ind with
  | h a b =>
    have ha := K.fst_mem_support_of_mem_edges hg
    have hb := K.snd_mem_support_of_mem_edges hg
    have hx := K.fst_mem_support_of_mem_edges hxyK
    have hy := K.snd_mem_support_of_mem_edges hxyK
    rcases Sym2.eq_iff.1 hg' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact hge (by rw [hinj ha hx h₁, hinj hb hy h₂])
    · exact hge (by rw [hinj ha hy h₁, hinj hb hx h₂, Sym2.eq_swap])

/-- **Contracting edges that lie on no simple cycle keeps a plant a plant** (`contract-plant`), p. 301.
The original says that this can be shown for one edge, and gives no argument; the structural graph is
obtained by contracting several edges at once, which this statement covers. Any two edges `e'` and
`f'` of a simple cycle `C'` of the contraction are the edges of a cut, by the cut of `Γ` with the
edge `e` that gives `e'` and another edge `g` of the simple cycle `K` through `e`. Indeed, `e` lies on
a cycle, or its cut would give a cut of the contraction that `C'` crosses once. The cut of `e` and of any
other edge of `K` gives a cut of the contraction that `C'` crosses at `e'`, so that `C'` contains the
images of all the edges of `K`. The classes of the vertices of `K` are distinct
(`contractMk_injOn_support`), so that at each of them `C'` has its two edges, the images of those of
`K`; hence every edge of `C'` is the image of an edge of `K`, and `f'` that of some `g`. -/
theorem isPlant_contract (hΓ : IsPlant Γ) : IsPlant (contract Γ F) := by
  refine isPlant_of_forall_cutEdgeSet (contract_connected hΓ.1)
    fun u' C' hC' e' he' f' hf' hef' => ?_
  have hsat : ∀ X : Set W, (∀ g ∈ cutEdgeSet Γ X, g ∉ F) → ∀ e ∈ F, ¬ Sym2.Crosses X e :=
    fun X hX e he hc => hX e ⟨hFΓ he, hc⟩ he
  obtain ⟨x, y, hxy, hxyF, rfl⟩ := exists_lift (C'.edges_subset_edgeSet he')
  -- The edge that gives `e'` lies on a simple cycle.
  have hcyc : IsCyclicEdge Γ s(x, y) := by
    by_contra hnc
    obtain ⟨X, hX⟩ := exists_cutEdgeSet_eq_singleton hxy (isBridge_of_not_isCyclicEdge hxy hnc)
    have h₁ := cutEdgeSet_contract_image (Γ := Γ) (hsat X fun g hg => by
      rw [hX, Set.mem_singleton_iff] at hg
      exact hg ▸ hxyF)
    rw [hX, Set.image_singleton] at h₁
    have he'X : Sym2.map (contractMk F) s(x, y) ∈
        cutEdgeSet (contract Γ F) (contractMk F '' X) := by
      rw [h₁]
      rfl
    obtain ⟨g, hg, hge, hgX⟩ := hC'.exists_other_crosses he' he'X.2
    have hg' : g ∈ cutEdgeSet (contract Γ F) (contractMk F '' X) :=
      ⟨C'.edges_subset_edgeSet hg, hgX⟩
    rw [h₁] at hg'
    exact hge hg'
  obtain ⟨u, K, hK, hxyK⟩ := hcyc
  -- The cut of `Γ` with the edge that gives `e'` and another edge of `K`.
  have hcutK : ∀ g ∈ K.edges, g ≠ s(x, y) → ∃ X : Set W,
      cutEdgeSet (contract Γ F) (contractMk F '' X) =
        {Sym2.map (contractMk F) s(x, y), Sym2.map (contractMk F) g} := by
    intro g hg hne
    obtain ⟨_, ⟨-, X, rfl, hX⟩, -⟩ := hΓ.existsUnique_cut_two 0 hK hxyK hg hne.symm
    refine ⟨X, ?_⟩
    rw [cutEdgeSet_contract_image (hsat X ?_), hX, Set.image_pair]
    rw [hX]
    rintro g' (rfl | rfl) hF'
    · exact hF _ hF' ⟨u, K, hK, hxyK⟩
    · exact hF _ hF' ⟨u, K, hK, hg⟩
  -- `C'` contains the images of the edges of `K`.
  have hKC : ∀ g ∈ K.edges, Sym2.map (contractMk F) g ∈ C'.edges := by
    intro g hg
    by_cases hne : g = s(x, y)
    · exact hne ▸ he'
    obtain ⟨X, hX⟩ := hcutK g hg hne
    have h₁ : Sym2.map (contractMk F) s(x, y) ∈ cutEdgeSet (contract Γ F) (contractMk F '' X) := by
      rw [hX]
      exact Or.inl rfl
    obtain ⟨g', hg', hg'e, hg'X⟩ := hC'.exists_other_crosses he' h₁.2
    have hg'' : g' ∈ cutEdgeSet (contract Γ F) (contractMk F '' X) :=
      ⟨C'.edges_subset_edgeSet hg', hg'X⟩
    rw [hX, Set.mem_insert_iff, Set.mem_singleton_iff] at hg''
    rcases hg'' with h' | h'
    · exact absurd h' hg'e
    · exact h' ▸ hg'
  have hinj := fun {a b : W} => contractMk_injOn_support hFΓ hF hK (x := a) (y := b)
  -- At the class of a vertex of `K`, the edges of `C'` are the images of those of `K`.
  have hdeg : ∀ w ∈ K.support, ∀ z', s(contractMk F w, z') ∈ C'.edges →
      ∃ g ∈ K.edges, Sym2.map (contractMk F) g = s(contractMk F w, z') := by
    intro w hw z' hz'
    obtain ⟨a, b, hab, ha, hb⟩ := hK.exists_pair hw
    have hab' : contractMk F a ≠ contractMk F b := fun h =>
      hab (hinj (K.snd_mem_support_of_mem_edges ha) (K.snd_mem_support_of_mem_edges hb) h)
    rcases hC'.eq_or_eq_of_mem_edges (hKC _ ha) (hKC _ hb) hab' hz' with rfl | rfl
    · exact ⟨_, ha, rfl⟩
    · exact ⟨_, hb, rfl⟩
  -- Every vertex of `C'` is the class of a vertex of `K`.
  have hsupp : ∀ c ∈ C'.support, c ∈ contractMk F '' {w | w ∈ K.support} := by
    intro c hc
    by_contra hcK
    have hx' : contractMk F x ∈ C'.support := C'.fst_mem_support_of_mem_edges he'
    obtain ⟨d, hd, a', ha', b', hb', rfl⟩ := C'.exists_mem_edges_crosses_of_mem_support hx' hc
      (X := contractMk F '' {w | w ∈ K.support}) fun h =>
        hcK (h.1 ⟨x, K.fst_mem_support_of_mem_edges hxyK, rfl⟩)
    obtain ⟨w, hw, rfl⟩ := ha'
    obtain ⟨g, hg, hgd⟩ := hdeg w hw b' hd
    induction g using Sym2.ind with
    | h a b =>
      have hb'' : b' ∈ s(contractMk F a, contractMk F b) := by
        rw [← Sym2.map_mk, hgd]
        exact Sym2.mem_mk_right _ _
      rcases Sym2.mem_iff.1 hb'' with rfl | rfl
      · exact hb' ⟨a, K.fst_mem_support_of_mem_edges hg, rfl⟩
      · exact hb' ⟨b, K.snd_mem_support_of_mem_edges hg, rfl⟩
  -- So `f'` is the image of an edge of `K`.
  induction f' using Sym2.ind with
  | h a' b' =>
    obtain ⟨w, hw, rfl⟩ := hsupp a' (C'.fst_mem_support_of_mem_edges hf')
    obtain ⟨g, hg, hgf⟩ := hdeg w hw b' hf'
    have hne : g ≠ s(x, y) := fun h => hef' (by rw [← hgf, h])
    obtain ⟨X, hX⟩ := hcutK g hg hne
    exact ⟨_, hX.trans (by rw [hgf])⟩

end Acyclic

end Dinitz1976
