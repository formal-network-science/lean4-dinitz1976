module

public import Dinitz1976.Internal
public import Dinitz1976.Plants

/-! # Section 6: the p-cuts and the t-cuts of a plant

Section 6 of the Russian original (pp. 302-303), which the translation lacks, studies the proper cuts
of the structural graph. In a `c`-plant with `c > 0`, the p-cuts are the one-edge cuts and the
two-edge cuts by two adjacent edges of one simple cycle (`IsPlant.isPCut_iff`), and a two-edge cut by
two non-adjacent edges is a t-cut (`IsPlant.isTCut_of_not_adj`).

When two cuts are transversal and one of them is proper, the other has an edge with both ends on
each side of it (`exists_adj_of_transversal`). Each corner of two transversal proper cuts of a plant
is the side of a proper cut (`IsPlant.isProperCut_inter`), so that a map that brings the proper cuts of
a plant onto the minimum cuts of a graph preserves transversality (`IsPlant.transversal_preimage`),
and brings the p-cuts onto the p-cuts and the t-cuts onto the t-cuts
(`IsPlant.image_pullCut_pCuts_tCuts`). -/

@[expose] public section

namespace Dinitz1976

universe u v

section Sets

variable {V : Type u} {E : Type v} {G : WeightedGraph V E} {X : Set V}

/-- The set `M_t(G)` of the t-cuts, each an unordered pair `{X, Xᶜ}` of complementary sets. -/
def WeightedGraph.tCuts (G : WeightedGraph V E) : Set (Sym2 (Set V)) :=
  {R | ∃ X, G.IsTCut X ∧ R = s(X, Xᶜ)}

theorem WeightedGraph.mem_minCuts_iff : s(X, Xᶜ) ∈ G.minCuts ↔ G.IsMinCut X := by
  constructor
  · rintro ⟨Y, hY, he⟩
    rcases Sym2.eq_iff.1 he with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact hY
    · exact hY.compl
  · exact fun h => ⟨X, h, rfl⟩

theorem WeightedGraph.mem_properCuts_iff : s(X, Xᶜ) ∈ G.properCuts ↔ G.IsProperCut X := by
  constructor
  · rintro ⟨Y, hY, he⟩
    rcases Sym2.eq_iff.1 he with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact hY
    · exact isProperCut_compl_iff.2 hY
  · exact fun h => ⟨X, h, rfl⟩

end Sets

variable {W : Type u} {Γ : SimpleGraph W} {S T X : Set W} {c : ℝ}

/-- In a `c`-plant with `c > 0`, the minimum cuts are the proper cuts. -/
theorem IsPlant.isMinCut_iff_isProperCut [Finite W] (hΓ : IsPlant Γ) (hc : 0 < c) :
    (cPlant Γ c).IsMinCut X ↔ (cPlant Γ c).IsProperCut X := by
  rw [← WeightedGraph.mem_minCuts_iff, hΓ.minCuts_eq hc, WeightedGraph.mem_properCuts_iff]

/-! ### Two transversal cuts -/

/-- When the side `T` of a proper cut meets both sides of `(S, Sᶜ)`, an edge of `(S, Sᶜ)` has both
ends in `T`: a walk in `T` joins a vertex of `S ∩ T` to one of `Sᶜ ∩ T`. -/
theorem exists_adj_of_isProperCut (hΓ : Γ.Connected) (hT : (cPlant Γ c).IsProperCut T)
    (h₁ : (S ∩ T).Nonempty) (h₂ : (Sᶜ ∩ T).Nonempty) : ∃ x ∈ S ∩ T, ∃ y ∈ Sᶜ ∩ T, Γ.Adj x y := by
  obtain ⟨hTn, hTc⟩ := hT.nonempty ((cPlant_connected c).2 hΓ)
  rw [cPlant_isProperCut_iff c hTn hTc] at hT
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  obtain ⟨x, hx, y, hy, hxy⟩ :=
    (hT.1 a ha.2 b hb.2).exists_adj_of_mem_of_notMem (X := S ∩ T) ha fun h => hb.1 h.1
  rw [SimpleGraph.deleteEdges_adj] at hxy
  have hyT : y ∈ T := by
    by_contra hyT
    exact hxy.2 ⟨hxy.1, x, hx.2, y, hyT, rfl⟩
  exact ⟨x, hx, y, ⟨fun hyS => hy ⟨hyS, hyT⟩, hyT⟩, hxy.1⟩

/-- **Two transversal cuts**: when `(S, Sᶜ)` is transversal to the proper cut `(T, Tᶜ)`, an edge of
`(S, Sᶜ)` has both ends in `T`, and another both ends in `Tᶜ`. -/
theorem exists_adj_of_transversal (hΓ : Γ.Connected) (hT : (cPlant Γ c).IsProperCut T)
    (h : Transversal S T) :
    (∃ x ∈ S ∩ T, ∃ y ∈ Sᶜ ∩ T, Γ.Adj x y) ∧ ∃ x ∈ S ∩ Tᶜ, ∃ y ∈ Sᶜ ∩ Tᶜ, Γ.Adj x y :=
  ⟨exists_adj_of_isProperCut hΓ hT h.1 h.2.2.1,
    exists_adj_of_isProperCut hΓ (WeightedGraph.isProperCut_compl_iff.2 hT) h.2.1 h.2.2.2⟩

/-- A cut whose edges share a vertex is parallel to every proper cut. -/
theorem not_transversal_of_forall_mem (hΓ : Γ.Connected) (hT : (cPlant Γ c).IsProperCut T) {v : W}
    (hv : ∀ e ∈ cutEdgeSet Γ S, v ∈ e) : ¬ Transversal S T := by
  intro h
  obtain ⟨⟨x, hx, y, hy, hxy⟩, ⟨x', hx', y', hy', hxy'⟩⟩ := exists_adj_of_transversal hΓ hT h
  have h₁ := Sym2.mem_iff.1 (hv s(x, y) ⟨hxy, x, hx.1, y, hy.1, rfl⟩)
  have h₂ := Sym2.mem_iff.1 (hv s(x', y') ⟨hxy', x', hx'.1, y', hy'.1, rfl⟩)
  have hvT : v ∈ T := by
    rcases h₁ with rfl | rfl
    exacts [hx.2, hy.2]
  rcases h₂ with rfl | rfl
  exacts [hx'.2 hvT, hy'.2 hvT]

/-! ### Transversal proper cuts of a plant -/

/-- A proper cut of a plant with two edges has all its edges on one simple cycle. -/
theorem IsPlant.exists_cycle_of_ne (hΓ : IsPlant Γ) (hS : (cPlant Γ c).IsProperCut S)
    {e₁ e₂ : Sym2 W} (he₁ : e₁ ∈ cutEdgeSet Γ S) (he₂ : e₂ ∈ cutEdgeSet Γ S) (hne : e₁ ≠ e₂) :
    ∃ (u : W) (C : Γ.Walk u u), C.IsCycle ∧ ∀ e ∈ cutEdgeSet Γ S, e ∈ C.edges := by
  rcases (hΓ.isProperCut_iff c S).1 hS with ⟨e, -, h⟩ | ⟨e, f, u, C, -, hC, he, hf, h⟩
  · rw [h, Set.mem_singleton_iff] at he₁ he₂
    exact absurd (he₁.trans he₂.symm) hne
  · refine ⟨u, C, hC, fun g hg => ?_⟩
    rw [h] at hg
    rcases hg with rfl | rfl
    · exact he
    · exact hf

/-- A proper cut of a plant with two edges `e₁` and `e₂` has no other edge. -/
theorem IsPlant.cutEdgeSet_eq_pair (hΓ : IsPlant Γ) (hS : (cPlant Γ c).IsProperCut S)
    {e₁ e₂ : Sym2 W} (he₁ : e₁ ∈ cutEdgeSet Γ S) (he₂ : e₂ ∈ cutEdgeSet Γ S) (hne : e₁ ≠ e₂) :
    cutEdgeSet Γ S = {e₁, e₂} := by
  rcases (hΓ.isProperCut_iff c S).1 hS with ⟨e, -, h⟩ | ⟨e, f, -, -, -, -, -, -, h⟩
  · rw [h, Set.mem_singleton_iff] at he₁ he₂
    exact absurd (he₁.trans he₂.symm) hne
  · rw [h, Set.mem_insert_iff, Set.mem_singleton_iff] at he₁ he₂
    rw [h]
    rcases he₁ with h₁ | h₁ <;> rcases he₂ with h₂ | h₂
    · exact absurd (h₁.trans h₂.symm) hne
    · rw [h₁, h₂]
    · rw [h₁, h₂, Set.pair_comm]
    · exact absurd (h₁.trans h₂.symm) hne

/-- **A corner of two transversal proper cuts of a plant is the side of a proper cut**: the edges of
the cut `(S ∩ T, (S ∩ T)ᶜ)` are the edge of `(S, Sᶜ)` with both ends in `T` and the edge of `(T, Tᶜ)` with
both ends in `S`, and the second is on a simple cycle. -/
theorem IsPlant.isProperCut_inter (hΓ : IsPlant Γ) (hS : (cPlant Γ c).IsProperCut S)
    (hT : (cPlant Γ c).IsProperCut T) (h : Transversal S T) : (cPlant Γ c).IsProperCut (S ∩ T) := by
  obtain ⟨⟨x, hx, y, hy, hxy⟩, ⟨x', hx', y', hy', hxy'⟩⟩ := exists_adj_of_transversal hΓ.1 hT h
  obtain ⟨⟨p, hp, q, hq, hpq⟩, ⟨p', hp', q', hq', hpq'⟩⟩ :=
    exists_adj_of_transversal hΓ.1 hS h.symm
  -- An edge with an end `a` in `A` and both ends in `B` is not one with both ends outside `A`.
  have ne : ∀ {A : Set W} {a b a' b' : W}, a ∈ A → a' ∉ A → b' ∉ A → s(a, b) ≠ s(a', b') := by
    intro A a b a' b' ha ha' hb' he
    have hmem : a ∈ s(a', b') := by
      rw [← he]
      exact Sym2.mem_mk_left a b
    rcases Sym2.mem_iff.1 hmem with rfl | rfl
    exacts [ha' ha, hb' ha]
  have hS₂ := hΓ.cutEdgeSet_eq_pair hS ⟨hxy, x, hx.1, y, hy.1, rfl⟩ ⟨hxy', x', hx'.1, y', hy'.1, rfl⟩
    (ne hx.2 hx'.2 hy'.2)
  have hgT : s(p, q) ∈ cutEdgeSet Γ T := ⟨hpq, p, hp.1, q, hq.1, rfl⟩
  have hhT : s(p', q') ∈ cutEdgeSet Γ T := ⟨hpq', p', hp'.1, q', hq'.1, rfl⟩
  have hneT : s(p, q) ≠ s(p', q') := ne hp.2 hp'.2 hq'.2
  have hT₂ := hΓ.cutEdgeSet_eq_pair hT hgT hhT hneT
  obtain ⟨u, C, hC, hTC⟩ := hΓ.exists_cycle_of_ne hT hgT hhT hneT
  have hcut : cutEdgeSet Γ (S ∩ T) = {s(x, y), s(p, q)} := by
    ext g
    constructor
    · rintro ⟨hg, a, ha, b, hb, rfl⟩
      by_cases hbS : b ∈ S
      · have hgT' : s(a, b) ∈ cutEdgeSet Γ T := ⟨hg, a, ha.2, b, fun hbT => hb ⟨hbS, hbT⟩, rfl⟩
        rw [hT₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hgT'
        exact Or.inr (hgT'.resolve_right (ne ha.1 hp'.2 hq'.2))
      · have hgS : s(a, b) ∈ cutEdgeSet Γ S := ⟨hg, a, ha.1, b, hbS, rfl⟩
        rw [hS₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hgS
        exact Or.inl (hgS.resolve_right (ne ha.2 hx'.2 hy'.2))
    · rintro (rfl | rfl)
      · exact ⟨hxy, x, hx, y, fun h' => hy.1 h'.1, rfl⟩
      · exact ⟨hpq, p, ⟨hp.2, hp.1⟩, q, fun h' => hq.1 h'.2, rfl⟩
  have hne : s(x, y) ≠ s(p, q) := fun he =>
    ne (b := x) hy.1 (not_not_intro hp.2) (not_not_intro hq.2) (by rw [Sym2.eq_swap, he])
  exact isProperCut_of_cutEdgeSet_eq_pair hΓ.1 c hne ⟨u, C, hC, hTC _ hgT⟩ hcut

/-- A plant with two vertices has a proper cut. -/
theorem IsPlant.exists_isProperCut (hΓ : IsPlant Γ) (c : ℝ) (hX : X.Nonempty) (hXc : Xᶜ.Nonempty) :
    ∃ T, (cPlant Γ c).IsProperCut T := by
  obtain ⟨e, he⟩ := cutEdgeSet_nonempty hΓ.1 hX hXc
  by_cases hcyc : IsCyclicEdge Γ e
  · obtain ⟨u, C, hC, heC⟩ := hcyc
    obtain ⟨f, hf, hfe, -⟩ := hC.exists_other_crosses heC he.2
    obtain ⟨_, ⟨⟨T, hT, -⟩, -⟩, -⟩ := hΓ.existsUnique_cut_two c hC heC hf hfe.symm
    exact ⟨T, hT⟩
  · obtain ⟨_, ⟨⟨T, hT, -⟩, -⟩, -⟩ := hΓ.existsUnique_cut_one c he.1 hcyc
    exact ⟨T, hT⟩

/-! ### The p-cuts and the t-cuts -/

/-- **A two-edge cut by two non-adjacent edges is a t-cut** (`plant-tcut`), p. 303. Let the edges
`u₁` and `u₂` of the simple cycle `C` give the cut `(X, Xᶜ)`, and let `u₁` join `a ∈ X` and `b ∈ Xᶜ`.
The original takes an edge `u'` of `C` between `u₁` and `u₂` on one part of `C` and an edge `u''` on the
other part: the cut given by `u'` and `u''` is minimum and transversal to `(X, Xᶜ)`. Here `u'` and `u''`
are the other edges of `C` at `a` and at `b`. Neither is `u₂`, which is not adjacent to `u₁`, so that
`u'` has both ends in `X` and `u''` both ends in `Xᶜ`; each of them has an end on each side of the cut
that they give. -/
theorem IsPlant.isTCut_of_not_adj [Finite W] (hΓ : IsPlant Γ) (hc : 0 < c) {u : W} {C : Γ.Walk u u}
    (hC : C.IsCycle) {e f : Sym2 W} (he : e ∈ C.edges) (hf : f ∈ C.edges)
    (hef : ¬ ∃ v, v ∈ e ∧ v ∈ f) (hX : cutEdgeSet Γ X = {e, f}) : (cPlant Γ c).IsTCut X := by
  have heX : e ∈ cutEdgeSet Γ X := hX ▸ Or.inl rfl
  have hne : e ≠ f := by
    rintro rfl
    obtain ⟨-, a, -, b, -, rfl⟩ := heX
    exact hef ⟨a, Sym2.mem_mk_left a b, Sym2.mem_mk_left a b⟩
  have hXm : (cPlant Γ c).IsMinCut X := (hΓ.isMinCut_iff_isProperCut hc).2
    (isProperCut_of_cutEdgeSet_eq_pair hΓ.1 c hne ⟨u, C, hC, hf⟩ hX)
  obtain ⟨-, a, ha, b, hb, rfl⟩ := heX
  have hab : a ≠ b := fun h => hb (h ▸ ha)
  -- The other edge of `C` at an end `z` of `u₁` has both ends on the side of `z`.
  have other : ∀ z ∈ s(a, b), ∃ w, s(z, w) ∈ C.edges ∧ (w ∈ X ↔ z ∈ X) := by
    intro z hz
    have hcross : Sym2.Crosses {z} s(a, b) := by
      rw [Sym2.crosses_mk]
      rcases Sym2.mem_iff.1 hz with rfl | rfl
      · simp [hab.symm]
      · simp [hab]
    obtain ⟨g, hg, hge, z', hz', w, -, rfl⟩ := hC.exists_other_crosses he hcross
    have hzz : z' = z := hz'
    rw [hzz] at hg hge
    have hgf : s(z, w) ≠ f := fun h => hef ⟨z, hz, h ▸ Sym2.mem_mk_left z w⟩
    refine ⟨w, hg, ?_⟩
    have hgX : s(z, w) ∉ cutEdgeSet Γ X := by
      rw [hX]
      rintro (h | h)
      exacts [hge h, hgf h]
    by_contra hcon
    exact hgX ⟨C.edges_subset_edgeSet hg, Sym2.crosses_mk.2 fun h => hcon h.symm⟩
  obtain ⟨w₁, hg₁, hw₁⟩ := other a (Sym2.mem_mk_left a b)
  obtain ⟨w₂, hg₂, hw₂⟩ := other b (Sym2.mem_mk_right a b)
  have h₁ : ∀ p ∈ s(a, w₁), p ∈ X := fun p hp => by
    rcases Sym2.mem_iff.1 hp with rfl | rfl
    exacts [ha, hw₁.2 ha]
  have h₂ : ∀ p ∈ s(b, w₂), p ∉ X := fun p hp => by
    rcases Sym2.mem_iff.1 hp with rfl | rfl
    exacts [hb, fun h => hb (hw₂.1 h)]
  have hne' : s(a, w₁) ≠ s(b, w₂) := fun h =>
    h₂ a (h ▸ Sym2.mem_mk_left a w₁) ha
  obtain ⟨_, ⟨hR, Y, rfl, hY⟩, -⟩ := hΓ.existsUnique_cut_two c hC hg₁ hg₂ hne'
  have hYm : (cPlant Γ c).IsMinCut Y :=
    (hΓ.isMinCut_iff_isProperCut hc).2 (WeightedGraph.mem_properCuts_iff.1 hR)
  have hg₁Y : s(a, w₁) ∈ cutEdgeSet Γ Y := hY ▸ Or.inl rfl
  have hg₂Y : s(b, w₂) ∈ cutEdgeSet Γ Y := hY ▸ Or.inr rfl
  obtain ⟨-, p₁, hp₁, q₁, hq₁, he₁⟩ := hg₁Y
  obtain ⟨-, p₂, hp₂, q₂, hq₂, he₂⟩ := hg₂Y
  refine ⟨hXm, Y, hYm, ⟨p₁, h₁ p₁ ?_, hp₁⟩, ⟨q₁, h₁ q₁ ?_, hq₁⟩, ⟨p₂, h₂ p₂ ?_, hp₂⟩,
    ⟨q₂, h₂ q₂ ?_, hq₂⟩⟩
  · rw [he₁]
    exact Sym2.mem_mk_left _ _
  · rw [he₁]
    exact Sym2.mem_mk_right _ _
  · rw [he₂]
    exact Sym2.mem_mk_left _ _
  · rw [he₂]
    exact Sym2.mem_mk_right _ _

/-- **The p-cuts of a plant** (`plant-pcuts`), p. 303. In a `c`-plant with `c > 0`, the p-cuts are the
one-edge cuts and the two-edge cuts by two adjacent edges of one simple cycle, which the original calls
extreme two-edge cuts. The original gives no argument. Any other proper cut is a two-edge cut by two
non-adjacent edges, which is a t-cut (`IsPlant.isTCut_of_not_adj`). The edges of a cut of the two
kinds share a vertex, so that it is parallel to every proper cut: a cut transversal to a proper
cut has an edge with both ends on each side of it (`exists_adj_of_transversal`). -/
theorem IsPlant.isPCut_iff [Finite W] (hΓ : IsPlant Γ) (hc : 0 < c) (X : Set W) :
    (cPlant Γ c).IsPCut X ↔
      (∃ e, ¬ IsCyclicEdge Γ e ∧ cutEdgeSet Γ X = {e}) ∨
      (∃ (e f : Sym2 W) (u : W) (C : Γ.Walk u u), e ≠ f ∧ C.IsCycle ∧ e ∈ C.edges ∧ f ∈ C.edges ∧
        (∃ v, v ∈ e ∧ v ∈ f) ∧ cutEdgeSet Γ X = {e, f}) := by
  constructor
  · intro hX
    rcases (hΓ.isProperCut_iff c X).1 ((hΓ.isMinCut_iff_isProperCut hc).1 hX.1) with
      h | ⟨e, f, u, C, hef, hC, he, hf, h⟩
    · exact Or.inl h
    · by_cases hadj : ∃ v, v ∈ e ∧ v ∈ f
      · exact Or.inr ⟨e, f, u, C, hef, hC, he, hf, hadj, h⟩
      · exact absurd (hΓ.isTCut_of_not_adj hc hC he hf hadj h) hX.not_isTCut
  · intro h
    have hXp : (cPlant Γ c).IsProperCut X := (hΓ.isProperCut_iff c X).2
      (h.imp id fun ⟨e, f, u, C, hef, hC, he, hf, _, h⟩ => ⟨e, f, u, C, hef, hC, he, hf, h⟩)
    obtain ⟨v, hv⟩ : ∃ v, ∀ e ∈ cutEdgeSet Γ X, v ∈ e := by
      rcases h with ⟨e, -, h⟩ | ⟨e, f, -, -, -, -, -, -, ⟨v, hve, hvf⟩, h⟩
      · induction e using Sym2.ind with
        | h a b =>
          refine ⟨a, fun g hg => ?_⟩
          rw [h, Set.mem_singleton_iff] at hg
          rw [hg]
          exact Sym2.mem_mk_left a b
      · refine ⟨v, fun g hg => ?_⟩
        rw [h] at hg
        rcases hg with rfl | rfl
        exacts [hve, hvf]
    refine ⟨(hΓ.isMinCut_iff_isProperCut hc).2 hXp, fun Y hY => ?_⟩
    exact not_transversal_of_forall_mem hΓ.1 ((hΓ.isMinCut_iff_isProperCut hc).1 hY) hv

/-! ### Maps with property (b) of the main result -/

section Pull

variable {V : Type u} {E : Type v} {G : WeightedGraph V E} {φ : V → W}

/-- The cuts that `φ*` makes of two parallel cuts are parallel. -/
theorem transversal_of_transversal_preimage (h : Transversal (φ ⁻¹' S) (φ ⁻¹' T)) :
    Transversal S T := by
  obtain ⟨⟨x₁, h₁⟩, ⟨x₂, h₂⟩, ⟨x₃, h₃⟩, ⟨x₄, h₄⟩⟩ := h
  exact ⟨⟨φ x₁, h₁⟩, ⟨φ x₂, h₂⟩, ⟨φ x₃, h₃⟩, ⟨φ x₄, h₄⟩⟩

theorem exists_preimage_eq_of_isMinCut (hb : pullCut φ '' (cPlant Γ c).properCuts = G.minCuts)
    {Y : Set V} (hY : G.IsMinCut Y) : ∃ T, (cPlant Γ c).IsProperCut T ∧ φ ⁻¹' T = Y := by
  have hY' : s(Y, Yᶜ) ∈ pullCut φ '' (cPlant Γ c).properCuts := by
    rw [hb]
    exact ⟨Y, hY, rfl⟩
  obtain ⟨_, ⟨T, hT, rfl⟩, he⟩ := hY'
  rw [pullCut_mk] at he
  rcases Sym2.eq_iff.1 he with ⟨h, -⟩ | ⟨-, h⟩
  · exact ⟨T, hT, h⟩
  · refine ⟨Tᶜ, WeightedGraph.isProperCut_compl_iff.2 hT, ?_⟩
    rw [Set.preimage_compl]
    exact h

theorem isMinCut_preimage (hb : pullCut φ '' (cPlant Γ c).properCuts = G.minCuts)
    (hT : (cPlant Γ c).IsProperCut T) : G.IsMinCut (φ ⁻¹' T) := by
  have hT' : pullCut φ s(T, Tᶜ) ∈ G.minCuts := by
    rw [← hb]
    exact ⟨_, ⟨T, hT, rfl⟩, rfl⟩
  rw [pullCut_mk] at hT'
  exact WeightedGraph.mem_minCuts_iff.1 hT'

/-- **A map with property (b) of the main result preserves transversality**: when `φ*` brings the
proper cuts of a plant onto the minimum cuts of `G`, it makes transversal cuts of two transversal
proper cuts. Each corner of the two cuts is the side of a proper cut (`IsPlant.isProperCut_inter`),
which `φ*` brings to a minimum cut, whose sides are nonempty. -/
theorem IsPlant.transversal_preimage (hΓ : IsPlant Γ)
    (hb : pullCut φ '' (cPlant Γ c).properCuts = G.minCuts) (hS : (cPlant Γ c).IsProperCut S)
    (hT : (cPlant Γ c).IsProperCut T) (h : Transversal S T) :
    Transversal (φ ⁻¹' S) (φ ⁻¹' T) := by
  have corner : ∀ {A B : Set W}, (cPlant Γ c).IsProperCut A → (cPlant Γ c).IsProperCut B →
      Transversal A B → (φ ⁻¹' A ∩ φ ⁻¹' B).Nonempty := fun hA hB hAB =>
    (isMinCut_preimage hb (hΓ.isProperCut_inter hA hB hAB)).1
  have hSc := WeightedGraph.isProperCut_compl_iff.2 hS
  have hTc := WeightedGraph.isProperCut_compl_iff.2 hT
  exact ⟨corner hS hT h, corner hS hTc (transversal_compl_right.2 h),
    corner hSc hT (transversal_compl_left.2 h),
    corner hSc hTc (transversal_compl_left.2 (transversal_compl_right.2 h))⟩

/-- **A map with property (b) of the main result brings the p-cuts onto the p-cuts and the t-cuts onto
the t-cuts**, since it preserves transversality and, by property (b), brings the minimum cuts of the
plant, its proper cuts, onto the minimum cuts of `G`. When `G` has no minimum cut, the plant has none
either. -/
theorem IsPlant.image_pullCut_pCuts_tCuts [Finite E] [Finite W] (hG : G.Connected)
    (hw : G.Positive) (hΓ : IsPlant Γ)
    (hb : pullCut φ '' (cPlant Γ G.minWeight).properCuts = G.minCuts) :
    pullCut φ '' (cPlant Γ G.minWeight).pCuts = G.pCuts ∧
      pullCut φ '' (cPlant Γ G.minWeight).tCuts = G.tCuts := by
  by_cases hX : ∃ X, G.IsMinCut X
  · obtain ⟨X, hX⟩ := hX
    have hc : 0 < G.minWeight := by
      rw [← hX.cutWeight_eq]
      exact hG.cutWeight_pos hw hX.1 hX.2.1
    have hm : ∀ S : Set W, (cPlant Γ G.minWeight).IsMinCut S ↔
        (cPlant Γ G.minWeight).IsProperCut S := fun S => hΓ.isMinCut_iff_isProperCut hc
    refine ⟨Set.Subset.antisymm ?_ ?_, Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨_, ⟨S, hS, rfl⟩, rfl⟩
      refine ⟨φ ⁻¹' S, ⟨isMinCut_preimage hb ((hm S).1 hS.1), fun Y hY hSY => ?_⟩, pullCut_mk φ S⟩
      obtain ⟨T, hT, rfl⟩ := exists_preimage_eq_of_isMinCut hb hY
      exact hS.2 T ((hm T).2 hT) (transversal_of_transversal_preimage hSY)
    · rintro _ ⟨X, hX, rfl⟩
      obtain ⟨S, hS, rfl⟩ := exists_preimage_eq_of_isMinCut hb hX.1
      refine ⟨s(S, Sᶜ), ⟨S, ⟨(hm S).2 hS, fun T hT hST => ?_⟩, rfl⟩, pullCut_mk φ S⟩
      exact hX.2 _ (isMinCut_preimage hb ((hm T).1 hT))
        (hΓ.transversal_preimage hb hS ((hm T).1 hT) hST)
    · rintro _ ⟨_, ⟨S, ⟨hSm, T, hTm, hST⟩, rfl⟩, rfl⟩
      exact ⟨φ ⁻¹' S, ⟨isMinCut_preimage hb ((hm S).1 hSm), φ ⁻¹' T,
        isMinCut_preimage hb ((hm T).1 hTm),
        hΓ.transversal_preimage hb ((hm S).1 hSm) ((hm T).1 hTm) hST⟩, pullCut_mk φ S⟩
    · rintro _ ⟨X, ⟨hXm, Y, hYm, hXY⟩, rfl⟩
      obtain ⟨S, hS, rfl⟩ := exists_preimage_eq_of_isMinCut hb hXm
      obtain ⟨T, hT, rfl⟩ := exists_preimage_eq_of_isMinCut hb hYm
      exact ⟨s(S, Sᶜ), ⟨S, ⟨(hm S).2 hS, T, (hm T).2 hT, transversal_of_transversal_preimage hXY⟩,
        rfl⟩, pullCut_mk φ S⟩
  · simp only [not_exists] at hX
    have hΓ₀ : ∀ S, ¬ (cPlant Γ G.minWeight).IsMinCut S := fun S hS => by
      obtain ⟨T, hT⟩ := hΓ.exists_isProperCut G.minWeight hS.1 hS.2.1
      exact hX _ (isMinCut_preimage hb hT)
    refine ⟨Set.Subset.antisymm ?_ ?_, Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨_, ⟨S, hS, rfl⟩, rfl⟩
      exact absurd hS.1 (hΓ₀ S)
    · rintro _ ⟨X, hX', rfl⟩
      exact absurd hX'.1 (hX X)
    · rintro _ ⟨_, ⟨S, hS, rfl⟩, rfl⟩
      exact absurd hS.1 (hΓ₀ S)
    · rintro _ ⟨X, hX', rfl⟩
      exact absurd hX'.1 (hX X)

end Pull

end Dinitz1976
