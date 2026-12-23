module

public import Dinitz1976.Structural.Labeling

/-! # Section 5: the structural graph is a plant

An edge of a cut of the system is the only edge of its cut, so that no simple cycle contains it. A simple
cycle therefore stays in one labeled bundle, and contains all the edges of the inserted cycle, since
two of them are the edges of a cut. -/

@[expose] public section

namespace Dinitz1976

universe u v

variable {V : Type u} {𝓛 : Set (Set V)} {Lab : Set (Set (Set V))} {cyc : Set V → Set V → Prop}

namespace Labeling

variable (D : Labeling 𝓛 Lab cyc)

include D

theorem exists_vertex_eq (L : Lab) {p : StructuralVertex 𝓛 Lab} (hp : p.bundle = L.1) :
    ∃ i, p = D.vertex L i := by
  obtain ⟨B, hB⟩ := L
  have hp' : p.bundle = B := hp
  subst hp'
  exact D.exists_vertex hB

/-- The inserted cycle of a labeled bundle, in `Γ'`. -/
def cycleHom (L : Lab) : SimpleGraph.cycleGraph (D.k L + 3) →g structuralGraph 𝓛 Lab cyc where
  toFun := D.vertex L
  map_rel' h := (D.adj_vertex L _ _).2 h

theorem not_isCyclicEdge_of_isPort {X : Set V} (hX : X ∈ 𝓛) {p q : StructuralVertex 𝓛 Lab}
    (hp : p.IsPort X) (hq : q.IsPort Xᶜ) : ¬ IsCyclicEdge (structuralGraph 𝓛 Lab cyc) s(p, q) :=
  not_isCyclicEdge_of_cutEdgeSet_eq_singleton (D.cutEdgeSet_side hX hp hq)

theorem isCyclicEdge_vertex (L : Lab) (i : Fin (D.k L + 3)) :
    IsCyclicEdge (structuralGraph 𝓛 Lab cyc) s(D.vertex L i, D.vertex L (i + 1)) := by
  refine ⟨_, (SimpleGraph.cycleGraph.cycle (D.k L)).map (D.cycleHom L),
    SimpleGraph.cycleGraph.isCycle_cycle.map (D.vertex_injective L), ?_⟩
  rw [SimpleGraph.Walk.edges_map, List.mem_map]
  exact ⟨_, mem_edges_of_isCycle SimpleGraph.cycleGraph.isCycle_cycle i, rfl⟩

/-- An edge of `Γ'` is cyclic when its ends are at one bundle. -/
theorem isCyclicEdge_iff {p q : StructuralVertex 𝓛 Lab} (h : (structuralGraph 𝓛 Lab cyc).Adj p q) :
    IsCyclicEdge (structuralGraph 𝓛 Lab cyc) s(p, q) ↔ p.bundle = q.bundle := by
  rcases D.edge_cases h with ⟨X, hX, hp, hq⟩ | ⟨L, i, j, rfl, rfl, hadj⟩
  · refine iff_of_false (D.not_isCyclicEdge_of_isPort hX hp hq) fun he => ?_
    have h₂ := hq.bundle_eq D.parallel
    rw [compl_compl] at h₂
    exact (D.parallel.bundles_of_cut hX).1 (h₂.symm.trans (he.symm.trans (hp.bundle_eq D.parallel)))
  · refine iff_of_true ?_ rfl
    obtain ⟨z, hz⟩ := exists_eq_of_mem_cycleGraph (e := s(i, j)) hadj
    have hz' := congr_arg (Sym2.map (D.vertex L)) hz
    rw [Sym2.map_mk, Sym2.map_mk] at hz'
    exact hz' ▸ D.isCyclicEdge_vertex L z

omit D in
theorem bundle_eq_of_walk {Γ : SimpleGraph (StructuralVertex 𝓛 Lab)} {a b : StructuralVertex 𝓛 Lab}
    (p : Γ.Walk a b) (h : ∀ x y, s(x, y) ∈ p.edges → x.bundle = y.bundle) :
    ∀ v ∈ p.support, v.bundle = a.bundle := by
  induction p with
  | nil => simp
  | cons hadj p ih =>
    intro v hv
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
    rcases hv with rfl | hv
    · rfl
    · exact (ih (fun x y hxy => h x y (by simp [hxy])) v hv).trans (h _ _ (by simp)).symm

/-- **A simple cycle of `Γ'` that contains an edge of an inserted cycle consists of the edges of this
cycle.** -/
theorem mem_edges_iff {u : StructuralVertex 𝓛 Lab} {C : (structuralGraph 𝓛 Lab cyc).Walk u u}
    (hC : C.IsCycle) {L : Lab} {i : Fin (D.k L + 3)}
    (hi : s(D.vertex L i, D.vertex L (i + 1)) ∈ C.edges) (e : Sym2 (StructuralVertex 𝓛 Lab)) :
    e ∈ C.edges ↔ ∃ j, e = s(D.vertex L j, D.vertex L (j + 1)) := by
  constructor
  · intro he
    have hedge : ∀ x y, s(x, y) ∈ C.edges → x.bundle = y.bundle := fun x y hxy =>
      (D.isCyclicEdge_iff (C.edges_subset_edgeSet hxy)).1 ⟨_, C, hC, hxy⟩
    have hsupp := bundle_eq_of_walk C hedge
    have hL : u.bundle = L.1 := (hsupp _ (C.fst_mem_support_of_mem_edges hi)).symm
    induction e using Sym2.ind with
    | h x y =>
      obtain ⟨a, rfl⟩ := D.exists_vertex_eq L ((hsupp x (C.fst_mem_support_of_mem_edges he)).trans hL)
      obtain ⟨b, rfl⟩ := D.exists_vertex_eq L ((hsupp y (C.snd_mem_support_of_mem_edges he)).trans hL)
      have hadj := (D.adj_vertex L a b).1 (C.edges_subset_edgeSet he)
      obtain ⟨z, hz⟩ := exists_eq_of_mem_cycleGraph (e := s(a, b)) hadj
      have hz' := congr_arg (Sym2.map (D.vertex L)) hz
      rw [Sym2.map_mk, Sym2.map_mk] at hz'
      exact ⟨z, hz'⟩
  · rintro ⟨j, rfl⟩
    by_cases hij : i = j
    · exact hij ▸ hi
    -- The two edges are those of a cut.
    obtain ⟨X, hX⟩ : ∃ X, cutEdgeSet (structuralGraph 𝓛 Lab cyc) X =
        {s(D.vertex L i, D.vertex L (i + 1)), s(D.vertex L j, D.vertex L (j + 1))} := by
      rcases lt_or_gt_of_ne hij with h | h
      · exact ⟨_, D.cutEdgeSet_arcSide L h⟩
      · exact ⟨_, (D.cutEdgeSet_arcSide L h).trans (Set.pair_comm _ _)⟩
    have hiX : s(D.vertex L i, D.vertex L (i + 1)) ∈ cutEdgeSet (structuralGraph 𝓛 Lab cyc) X :=
      hX ▸ Or.inl rfl
    obtain ⟨f, hf, hfi, hfX⟩ := hC.exists_other_crosses hi hiX.2
    have hf' : f ∈ cutEdgeSet (structuralGraph 𝓛 Lab cyc) X := ⟨C.edges_subset_edgeSet hf, hfX⟩
    rw [hX] at hf'
    rcases hf' with rfl | hf'
    · exact absurd rfl hfi
    · rw [Set.mem_singleton_iff] at hf'
      exact hf' ▸ hf

theorem reachable_of_bundle_eq {p q : StructuralVertex 𝓛 Lab} (h : p.bundle = q.bundle) :
    (structuralGraph 𝓛 Lab cyc).Reachable p q := by
  by_cases hL : p.bundle ∈ Lab
  · obtain ⟨L, hpL⟩ : ∃ L : Lab, p.bundle = L.1 := ⟨⟨_, hL⟩, rfl⟩
    obtain ⟨i, rfl⟩ := D.exists_vertex_eq L hpL
    obtain ⟨j, rfl⟩ := D.exists_vertex_eq L (h.symm.trans hpL)
    exact (SimpleGraph.connected_cycleGraph_add_one.preconnected i j).map (D.cycleHom _)
  · rcases p with ⟨B, hB, hBL⟩ | p
    · rcases q with ⟨B', hB', hBL'⟩ | q
      · have h' : B = B' := h
        subst h'
        rfl
      · have h' : B = q.1.1 := h
        exact absurd (h' ▸ q.2.2.1) hL
    · exact absurd p.2.2.1 hL

theorem connected : (structuralGraph 𝓛 Lab cyc).Connected := by
  have h := D.parallel
  rw [SimpleGraph.connected_iff]
  constructor
  · -- Along the walk of the structural tree between the two bundles.
    have key : ∀ {B B' : Bundle 𝓛} (_ : (structuralTree 𝓛).Walk B B') (p q : StructuralVertex 𝓛 Lab),
        p.toBundle = B → q.toBundle = B' → (structuralGraph 𝓛 Lab cyc).Reachable p q := by
      intro B B' w
      induction w with
      | nil =>
        rintro p q hp hq
        exact D.reachable_of_bundle_eq (congr_arg Subtype.val (hp.trans hq.symm))
      | cons hadj w ih =>
        rintro p q hp hq
        obtain ⟨X, hX, hX'⟩ := (structuralTree_adj_iff h).1 hadj
        have hX𝓛 := (h.eq_branches_of_mem (Subtype.prop _) hX).1
        obtain ⟨p₁, hp₁⟩ := StructuralVertex.exists_isPort (Lab := Lab) h hX𝓛
        obtain ⟨q₁, hq₁⟩ := StructuralVertex.exists_isPort (Lab := Lab) h (h.compl_mem X hX𝓛)
        have e₁ : p.bundle = p₁.bundle := (congr_arg Subtype.val hp).trans
          ((h.eq_branches_of_mem (Subtype.prop _) hX).2.trans (hp₁.bundle_eq h).symm)
        have e₂ : q₁.toBundle = _ := Subtype.ext ((hq₁.bundle_eq h).trans
          (h.eq_branches_of_mem (Subtype.prop _) hX').2.symm)
        exact (D.reachable_of_bundle_eq e₁).trans
          ((D.adj_of_isPort hX𝓛 hp₁ hq₁).reachable.trans (ih q₁ q e₂ hq))
    intro p q
    obtain ⟨w⟩ := h.structuralTree_isTree.connected.preconnected p.toBundle q.toBundle
    exact key w p q rfl rfl
  · obtain ⟨B, hB⟩ := exists_isBundle 𝓛
    by_cases hL : B ∈ Lab
    · exact ⟨D.vertex ⟨B, hL⟩ 0⟩
    · exact ⟨.inl ⟨B, hB, hL⟩⟩

/-- `Γ'` is a plant. -/
theorem isPlant : IsPlant (structuralGraph 𝓛 Lab cyc) := by
  refine isPlant_iff_edgeInOneCycle.2 ⟨D.connected, fun u v C C' hC hC' e he he' => ?_⟩
  obtain ⟨L, i, rfl⟩ : ∃ (L : Lab) (i : Fin (D.k L + 3)),
      e = s(D.vertex L i, D.vertex L (i + 1)) := by
    induction e using Sym2.ind with
    | h p q =>
      have hadj := C.edges_subset_edgeSet he
      rcases D.edge_cases hadj with ⟨X, hX, hp, hq⟩ | ⟨L, i, j, rfl, rfl, hij⟩
      · exact absurd ⟨_, C, hC, he⟩ (D.not_isCyclicEdge_of_isPort hX hp hq)
      · obtain ⟨z, hz⟩ := exists_eq_of_mem_cycleGraph (e := s(i, j)) hij
        have hz' := congr_arg (Sym2.map (D.vertex L)) hz
        rw [Sym2.map_mk, Sym2.map_mk] at hz'
        exact ⟨L, z, hz'⟩
  exact toSubgraph_eq_of_edges hC hC' fun f => by
    rw [D.mem_edges_iff hC he, D.mem_edges_iff hC' he']

/-- **The proper cuts of `Γ'`**: the sides of the cuts of the system, and the parts of `Γ'` behind the
arcs of the inserted cycles. -/
theorem properCuts_eq (c : ℝ) :
    (cPlant (structuralGraph 𝓛 Lab cyc) c).properCuts =
      {R | (∃ X ∈ 𝓛, R = s(structuralSide Lab 𝓛 X, (structuralSide Lab 𝓛 X)ᶜ)) ∨
        ∃ (L : Lab) (i j : Fin (D.k L + 3)), i < j ∧
          R = s(D.arcSide L i j, (D.arcSide L i j)ᶜ)} := by
  have hP := D.isPlant
  ext R
  constructor
  · rintro ⟨S, hS, rfl⟩
    rcases (hP.isProperCut_iff c S).1 hS with ⟨e, he, h⟩ | ⟨e, f, u, C, hef, hC, he, hf, h⟩
    · left
      have heS : e ∈ cutEdgeSet (structuralGraph 𝓛 Lab cyc) S := h ▸ rfl
      induction e using Sym2.ind with
      | h p q =>
        rcases D.edge_cases heS.1 with ⟨X, hX, hp, hq⟩ | ⟨L, i, j, rfl, rfl, -⟩
        · exact ⟨X, hX, sym2_eq_of_cutEdgeSet_eq hP.1 (h.trans (D.cutEdgeSet_side hX hp hq).symm)⟩
        · exact absurd ((D.isCyclicEdge_iff heS.1).2 rfl) he
    · right
      obtain ⟨L, i, rfl⟩ : ∃ (L : Lab) (i : Fin (D.k L + 3)),
          e = s(D.vertex L i, D.vertex L (i + 1)) := by
        induction e using Sym2.ind with
        | h p q =>
          have hadj := C.edges_subset_edgeSet he
          rcases D.edge_cases hadj with ⟨X, hX, hp, hq⟩ | ⟨L, i, j, rfl, rfl, hij⟩
          · exact absurd ⟨_, C, hC, he⟩ (D.not_isCyclicEdge_of_isPort hX hp hq)
          · obtain ⟨z, hz⟩ := exists_eq_of_mem_cycleGraph (e := s(i, j)) hij
            have hz' := congr_arg (Sym2.map (D.vertex L)) hz
            rw [Sym2.map_mk, Sym2.map_mk] at hz'
            exact ⟨L, z, hz'⟩
      obtain ⟨j, rfl⟩ := (D.mem_edges_iff hC he f).1 hf
      have hij : i ≠ j := fun h' => hef (h' ▸ rfl)
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · exact ⟨L, i, j, hlt, sym2_eq_of_cutEdgeSet_eq hP.1
          (h.trans (D.cutEdgeSet_arcSide L hlt).symm)⟩
      · exact ⟨L, j, i, hlt, sym2_eq_of_cutEdgeSet_eq hP.1
          (h.trans ((Set.pair_comm _ _).trans (D.cutEdgeSet_arcSide L hlt).symm))⟩
  · rintro (⟨X, hX, rfl⟩ | ⟨L, i, j, hij, rfl⟩)
    · obtain ⟨p, hp⟩ := StructuralVertex.exists_isPort (Lab := Lab) D.parallel hX
      obtain ⟨q, hq⟩ := StructuralVertex.exists_isPort (Lab := Lab) D.parallel
        (D.parallel.compl_mem X hX)
      exact ⟨_, isProperCut_of_cutEdgeSet_eq_singleton hP.1 c (D.cutEdgeSet_side hX hp hq), rfl⟩
    · refine ⟨_, isProperCut_of_cutEdgeSet_eq_pair hP.1 c (fun he => hij.ne ?_)
        (D.isCyclicEdge_vertex L j) (D.cutEdgeSet_arcSide L hij), rfl⟩
      have := congr_arg (Sym2.map (Function.invFun (D.vertex L))) he
      simp only [Sym2.map_mk, Function.leftInverse_invFun (D.vertex_injective L) _] at this
      exact eq_of_edge_eq this

/-! ### The map from the vertices -/

/-- The labeled bundles have no attributed vertex. -/
theorem psi_notMem (hcov : ∀ (L : Lab) (v : V), ∃ i, v ∈ D.x L i) (v : V) :
    (D.parallel.psi v).1 ∉ Lab := fun hL => by
  obtain ⟨i, hi⟩ := hcov ⟨_, hL⟩ v
  exact (D.parallel.existsUnique_attributed v).choose_spec.1.2 _ (D.x_mem ⟨_, hL⟩ i) hi

/-- The map `φ` from the vertices of the given set to those of `Γ'`: the bundle to which a vertex is
attributed. -/
noncomputable def phi (hcov : ∀ (L : Lab) (v : V), ∃ i, v ∈ D.x L i) (v : V) :
    StructuralVertex 𝓛 Lab :=
  .inl ⟨(D.parallel.psi v).1, (D.parallel.psi v).2, D.psi_notMem hcov v⟩

/-- The union of the sides of the labeled bundle `L` in the arc from `i + 1` to `j`. -/
def arcUnion (L : Lab) (i j : Fin (D.k L + 3)) : Set V := {v | ∃ l, i < l ∧ l ≤ j ∧ v ∈ D.x L l}

variable (hcov : ∀ (L : Lab) (v : V), ∃ i, v ∈ D.x L i)

theorem phi_eq_iff {v₁ v₂ : V} :
    D.phi hcov v₁ = D.phi hcov v₂ ↔ ∀ X ∈ 𝓛, v₁ ∈ X ↔ v₂ ∈ X := by
  rw [← D.parallel.psi_eq_iff]
  constructor
  · intro h
    exact Subtype.ext (congr_arg StructuralVertex.bundle h)
  · intro h
    have h' : (D.parallel.psi v₁).1 = (D.parallel.psi v₂).1 := congr_arg Subtype.val h
    exact congr_arg Sum.inl (Subtype.ext h')

theorem phi_mem_side_iff {X : Set V} (hX : X ∈ 𝓛) {v : V} :
    D.phi hcov v ∈ structuralSide Lab 𝓛 X ↔ v ∈ X := by
  have := Set.ext_iff.1 (D.parallel.preimage_bundleSide hX) v
  exact this

theorem preimage_side {X : Set V} (hX : X ∈ 𝓛) :
    D.phi hcov ⁻¹' structuralSide Lab 𝓛 X = X := by
  ext v
  exact D.phi_mem_side_iff hcov hX

theorem preimage_arcSide (L : Lab) (i j : Fin (D.k L + 3)) :
    D.phi hcov ⁻¹' D.arcSide L i j = D.arcUnion L i j := by
  have hx : ∀ l, D.x L l ∈ 𝓛 := fun l =>
    (D.parallel.eq_branches_of_mem (D.isBundle L) (D.x_mem L l)).1
  ext v
  constructor
  · rintro ⟨l, h₁, h₂, h₃ | h₃⟩
    · exact ⟨l, h₁, h₂, (D.phi_mem_side_iff hcov (hx l)).1 h₃⟩
    · exact absurd h₃ (by simp [phi, vertex])
  · rintro ⟨l, h₁, h₂, h₃⟩
    exact ⟨l, h₁, h₂, Or.inl ((D.phi_mem_side_iff hcov (hx l)).2 h₃)⟩

/-- **The cuts that `φ*` makes of the proper cuts of `Γ'`** are the cuts of the system and those of the arcs
of the inserted cycles. -/
theorem image_pullCut_phi (c : ℝ) :
    pullCut (D.phi hcov) '' (cPlant (structuralGraph 𝓛 Lab cyc) c).properCuts =
      {R | (∃ X ∈ 𝓛, R = s(X, Xᶜ)) ∨ ∃ (L : Lab) (i j : Fin (D.k L + 3)), i < j ∧
        R = s(D.arcUnion L i j, (D.arcUnion L i j)ᶜ)} := by
  rw [D.properCuts_eq c]
  ext R
  constructor
  · rintro ⟨_, ⟨X, hX, rfl⟩ | ⟨L, i, j, hij, rfl⟩, rfl⟩
    · exact Or.inl ⟨X, hX, by rw [pullCut_mk, D.preimage_side hcov hX]⟩
    · exact Or.inr ⟨L, i, j, hij, by rw [pullCut_mk, D.preimage_arcSide]⟩
  · rintro (⟨X, hX, rfl⟩ | ⟨L, i, j, hij, rfl⟩)
    · exact ⟨_, Or.inl ⟨X, hX, rfl⟩, by rw [pullCut_mk, D.preimage_side hcov hX]⟩
    · exact ⟨_, Or.inr ⟨L, i, j, hij, rfl⟩, by rw [pullCut_mk, D.preimage_arcSide]⟩

/-! ### The arcs of an inserted cycle -/

variable {D}

omit hcov in
theorem disjoint_x (L : Lab) {i j : Fin (D.k L + 3)} (hij : i ≠ j) : Disjoint (D.x L i) (D.x L j) :=
  D.parallel.disjoint_of_mem (D.isBundle L) (D.x_mem L i) (D.x_mem L j) fun h =>
    hij (D.injective L h)

omit hcov in
theorem mem_arcUnion_iff (L : Lab) {i j l : Fin (D.k L + 3)} {v : V} (hv : v ∈ D.x L l) :
    v ∈ D.arcUnion L i j ↔ i < l ∧ l ≤ j := by
  constructor
  · rintro ⟨l', h₁, h₂, h₃⟩
    by_cases h : l = l'
    · exact h ▸ ⟨h₁, h₂⟩
    · exact absurd h₃ (Set.disjoint_left.1 (disjoint_x L h) hv)
  · exact fun h => ⟨l, h.1, h.2, hv⟩

omit hcov in
/-- The arcs of the cycle, up to complement, give different cuts. -/
theorem arcUnion_injective (L : Lab) {i j i' j' : Fin (D.k L + 3)} (hij : i < j) (hij' : i' < j')
    (h : s(D.arcUnion L i j, (D.arcUnion L i j)ᶜ) = s(D.arcUnion L i' j', (D.arcUnion L i' j')ᶜ)) :
    i = i' ∧ j = j' := by
  have hx : ∀ l, (D.x L l).Nonempty := fun l =>
    D.parallel.nonempty _ (D.parallel.eq_branches_of_mem (D.isBundle L) (D.x_mem L l)).1
  rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨h, -⟩
  · have key : ∀ l, (i < l ∧ l ≤ j) ↔ (i' < l ∧ l ≤ j') := fun l => by
      obtain ⟨v, hv⟩ := hx l
      rw [← mem_arcUnion_iff L hv, ← mem_arcUnion_iff L hv, h]
    have h₁ := (key j).1 ⟨hij, le_rfl⟩
    have h₂ := (key j').2 ⟨hij', le_rfl⟩
    refine ⟨?_, le_antisymm h₁.2 h₂.2⟩
    rcases lt_trichotomy i i' with h' | h' | h'
    · exact absurd ((key i').1 ⟨h', (h₁.1).le⟩).1 (lt_irrefl _)
    · exact h'
    · exact absurd ((key i).2 ⟨h', (h₂.1).le⟩).1 (lt_irrefl _)
  · -- The first side of the bundle is in no arc.
    exfalso
    obtain ⟨v, hv⟩ := hx 0
    have h₁ : v ∉ D.arcUnion L i j := fun hc =>
      absurd ((mem_arcUnion_iff L hv).1 hc).1 (Fin.not_lt_zero i)
    rw [h, Set.mem_compl_iff, not_not] at h₁
    exact absurd ((mem_arcUnion_iff L hv).1 h₁).1 (Fin.not_lt_zero i')

omit hcov in
theorem saturated_arcUnion (L : Lab) (i j : Fin (D.k L + 3)) : Saturated L.1 (D.arcUnion L i j) := by
  intro Y hY
  obtain ⟨l, rfl⟩ : Y ∈ Set.range (D.x L) := D.range_eq L ▸ hY
  by_cases h : i < l ∧ l ≤ j
  · exact Or.inl fun v hv => (mem_arcUnion_iff L hv).2 h
  · exact Or.inr fun v hv hv' => h ((mem_arcUnion_iff L hv).1 hv')

end Labeling

end Dinitz1976
