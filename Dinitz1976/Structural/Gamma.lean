module

public import Dinitz1976.Contraction
public import Dinitz1976.PlantPCuts
public import Dinitz1976.Structural.Plant

/-! # Section 5: the structural graph `Γ`

The original obtains its structural graph `Γ` from `Γ'` (pp. 301-302): it contracts each edge
`[x_{S,S'}, x_{S'}]` from a vertex inserted for a labeled bundle `S` to an unlabeled bundle `S'` into
`x_{S'}`, and each edge `[x_{S,S'}, x_{S',S}]` between two inserted vertices into a new vertex
`x_{[S,S']}`. These are the edges of the cuts of the system with an end at an inserted vertex
(`contractedEdges`), and `Γ` is `gammaGraph`, the graph `contract Γ' (contractedEdges 𝓛 Lab)`. The map
`φ'` (`phiPrime`) brings an unlabeled bundle to its vertex of `Γ`; it is one-to-one onto the vertices
of `Γ` other than the new ones (`phiPrime_injective`, `range_phiPrime`).

The class of a vertex of `Γ'` in `Γ` is told by `contractKey`: the bundle into which it is contracted,
or the cut whose edge is contracted into a new vertex.

The proper cuts of `Γ` are those of `Γ'` that no contracted edge crosses; they give the same cuts of
the vertices as all the proper cuts of `Γ'` (`Labeling.image_pullCut_phi_gamma`). -/

@[expose] public section

namespace Dinitz1976

universe u v

variable {V : Type u} {E : Type v} {𝓛 : Set (Set V)} {Lab : Set (Set (Set V))}
  {cyc : Set V → Set V → Prop}

/-- A vertex of `Γ'` inserted for a side of a labeled bundle. -/
def StructuralVertex.IsInserted : StructuralVertex 𝓛 Lab → Prop
  | .inl _ => False
  | .inr _ => True

theorem StructuralVertex.bundle_mem_of_isInserted {p : StructuralVertex 𝓛 Lab} (hp : p.IsInserted) :
    p.bundle ∈ Lab := by
  rcases p with B | p
  · exact hp.elim
  · exact p.2.2.1

theorem StructuralVertex.bundle_notMem_of_not_isInserted {p : StructuralVertex 𝓛 Lab}
    (hp : ¬ p.IsInserted) : p.bundle ∉ Lab := by
  rcases p with B | p
  · exact B.2.2
  · exact (hp trivial).elim

variable (𝓛 Lab) in
/-- The edges of `Γ'` that the original contracts: the edges of the cuts of the system with an end at
an inserted vertex, `[x_{S,S'}, x_{S'}]` and `[x_{S,S'}, x_{S',S}]`. -/
def contractedEdges : Set (Sym2 (StructuralVertex 𝓛 Lab)) :=
  {e | ∃ X ∈ 𝓛, ∃ p q : StructuralVertex 𝓛 Lab, p.IsPort X ∧ q.IsPort Xᶜ ∧ p.IsInserted ∧
    e = s(p, q)}

variable (𝓛 Lab) in
/-- The vertices of the structural graph `Γ`: the classes of the vertices of `Γ'` that the contracted
edges join. -/
abbrev GammaVertex : Type u := (SimpleGraph.fromEdgeSet (contractedEdges 𝓛 Lab)).ConnectedComponent

variable (𝓛 Lab cyc) in
/-- The structural graph `Γ` of the original: `Γ'` with the edges `contractedEdges` contracted. -/
def gammaGraph : SimpleGraph (GammaVertex 𝓛 Lab) :=
  contract (structuralGraph 𝓛 Lab cyc) (contractedEdges 𝓛 Lab)

/-- The structural graph `Γ = Γ(G)` of the original. -/
def gammaOf (G : WeightedGraph V E) : SimpleGraph (GammaVertex (pSystem G) (labeledBundles G)) :=
  gammaGraph (pSystem G) (labeledBundles G) fun Y Y' => (G.edgesBetween Y Y').Nonempty

/-- The map `φ'` from the unlabeled bundles to the vertices of `Γ`. -/
def phiPrime (B : {B : Set (Set V) // IsBundle 𝓛 B ∧ B ∉ Lab}) : GammaVertex 𝓛 Lab :=
  contractMk _ (.inl B)

variable (𝓛 Lab) in
/-- The set `V_р` of the new vertices `x_{[S,S']}` of `Γ`, into which the edge between two inserted
vertices is contracted. -/
def newVertices : Set (GammaVertex 𝓛 Lab) :=
  {c | ∃ X ∈ 𝓛, ∃ p q : StructuralVertex 𝓛 Lab, p.IsPort X ∧ q.IsPort Xᶜ ∧ p.IsInserted ∧
    q.IsInserted ∧ contractMk _ p = c}

variable (𝓛 Lab) in
open Classical in
/-- What the class of a vertex of `Γ'` in `Γ` is: the bundle into which it is contracted, or the cut
whose edge is contracted into a new vertex. -/
noncomputable def contractKey : StructuralVertex 𝓛 Lab → Set (Set V) ⊕ Sym2 (Set V)
  | .inl B => .inl B.1
  | .inr p => if branches 𝓛 p.1.2 ∈ Lab then .inr s(p.1.2, p.1.2ᶜ) else .inl (branches 𝓛 p.1.2)

section Key

variable (h : IsParallelSystem 𝓛)
include h

theorem contractKey_eq_of_isPort {X : Set V} {p q : StructuralVertex 𝓛 Lab} (hp : p.IsPort X)
    (hq : q.IsPort Xᶜ) (hpi : p.IsInserted) : contractKey 𝓛 Lab p = contractKey 𝓛 Lab q := by
  have hqb : q.bundle = branches 𝓛 X := by
    have := hq.bundle_eq h
    rwa [compl_compl] at this
  have hpb : p.bundle = branches 𝓛 Xᶜ := hp.bundle_eq h
  rcases p with B | r
  · exact hpi.elim
  · have hr : r.1.2 = X := hp
    have hr' : r.1.1 = branches 𝓛 Xᶜ := hpb
    have hrL : branches 𝓛 Xᶜ ∈ Lab := hr' ▸ r.2.2.1
    rcases q with B | t
    · have hB : B.1 = branches 𝓛 X := hqb
      have hBL : branches 𝓛 r.1.2 ∉ Lab := by
        rw [hr, ← hB]
        exact B.2.2
      simp only [contractKey, hBL, ↓reduceIte]
      rw [hr, hB]
    · have ht : t.1.2 = Xᶜ := hq
      have ht' : t.1.1 = branches 𝓛 X := hqb
      have htL : branches 𝓛 r.1.2 ∈ Lab := by
        rw [hr, ← ht']
        exact t.2.2.1
      have hrL' : branches 𝓛 t.1.2 ∈ Lab := by
        rw [ht]
        exact hrL
      simp only [contractKey, htL, hrL', ↓reduceIte]
      rw [hr, ht, compl_compl]
      exact congrArg Sum.inr Sym2.eq_swap

theorem contractKey_eq_of_mem {p q : StructuralVertex 𝓛 Lab} (he : s(p, q) ∈ contractedEdges 𝓛 Lab) :
    contractKey 𝓛 Lab p = contractKey 𝓛 Lab q := by
  obtain ⟨X, -, p', q', hp', hq', hins, he'⟩ := he
  rcases Sym2.eq_iff.1 he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact contractKey_eq_of_isPort h hp' hq' hins
  · exact (contractKey_eq_of_isPort h hp' hq' hins).symm

theorem contractKey_eq_of_contractMk_eq {p q : StructuralVertex 𝓛 Lab}
    (hpq : contractMk (contractedEdges 𝓛 Lab) p = contractMk _ q) :
    contractKey 𝓛 Lab p = contractKey 𝓛 Lab q := by
  obtain ⟨w⟩ := contractMk_eq_iff.1 hpq
  clear hpq
  induction w with
  | nil => rfl
  | cons hadj w ih =>
    exact (contractKey_eq_of_mem h ((SimpleGraph.fromEdgeSet_adj _).1 hadj).1).trans ih

/-- `φ'` is one-to-one. -/
theorem phiPrime_injective : Function.Injective (phiPrime (𝓛 := 𝓛) (Lab := Lab)) := by
  intro B B' hBB'
  have := contractKey_eq_of_contractMk_eq h hBB'
  simp only [contractKey, Sum.inl.injEq] at this
  exact Subtype.ext this

/-- `φ'` maps onto the vertices of `Γ` other than the new ones. -/
theorem range_phiPrime : Set.range (phiPrime (𝓛 := 𝓛) (Lab := Lab)) = (newVertices 𝓛 Lab)ᶜ := by
  ext c
  constructor
  · rintro ⟨B, rfl⟩ ⟨X, -, p, q, hp, hq, hpi, hqi, hpc⟩
    have hkey := contractKey_eq_of_contractMk_eq h hpc
    rcases p with B' | r
    · exact hpi.elim
    · have hr : r.1.2 = X := hp
      have hqb : q.bundle = branches 𝓛 X := by
        have := hq.bundle_eq h
        rwa [compl_compl] at this
      have hL : branches 𝓛 r.1.2 ∈ Lab := by
        rw [hr, ← hqb]
        exact q.bundle_mem_of_isInserted hqi
      simp only [contractKey, hL, ↓reduceIte] at hkey
      exact Sum.inr_ne_inl hkey
  · intro hc
    obtain ⟨r, rfl⟩ := contractMk_surjective c
    rcases r with B | r
    · exact ⟨B, rfl⟩
    · have hY : r.1.2 ∈ 𝓛 := (h.eq_branches_of_mem r.2.1 r.2.2.2).1
      obtain ⟨q, hq⟩ := StructuralVertex.exists_isPort (Lab := Lab) h (h.compl_mem _ hY)
      have hF : s(.inr r, q) ∈ contractedEdges 𝓛 Lab := ⟨_, hY, .inr r, q, rfl, hq, trivial, rfl⟩
      rcases q with B | t
      · exact ⟨B, (contractMk_eq_of_mem hF).symm⟩
      · exact absurd ⟨_, hY, .inr r, .inr t, rfl, hq, trivial, trivial, rfl⟩ hc

end Key

namespace Labeling

variable (D : Labeling 𝓛 Lab cyc)

include D

theorem contractedEdges_subset : contractedEdges 𝓛 Lab ⊆ (structuralGraph 𝓛 Lab cyc).edgeSet := by
  rintro _ ⟨X, hX, p, q, hp, hq, -, rfl⟩
  exact D.adj_of_isPort hX hp hq

theorem not_isCyclicEdge_of_mem_contractedEdges {e : Sym2 (StructuralVertex 𝓛 Lab)}
    (he : e ∈ contractedEdges 𝓛 Lab) : ¬ IsCyclicEdge (structuralGraph 𝓛 Lab cyc) e := by
  obtain ⟨X, hX, p, q, hp, hq, -, rfl⟩ := he
  exact D.not_isCyclicEdge_of_isPort hX hp hq

/-- `Γ` is a plant. -/
theorem isPlant_gammaGraph : IsPlant (gammaGraph 𝓛 Lab cyc) :=
  isPlant_contract D.contractedEdges_subset (fun _ he => D.not_isCyclicEdge_of_mem_contractedEdges he)
    D.isPlant

/-- A cut of `Γ'` whose edges lie on simple cycles is crossed by no contracted edge. -/
theorem not_crosses_of_forall_isCyclicEdge {S : Set (StructuralVertex 𝓛 Lab)}
    (hS : ∀ g ∈ cutEdgeSet (structuralGraph 𝓛 Lab cyc) S, IsCyclicEdge (structuralGraph 𝓛 Lab cyc) g) :
    ∀ e ∈ contractedEdges 𝓛 Lab, ¬ Sym2.Crosses S e := fun e he hc =>
  D.not_isCyclicEdge_of_mem_contractedEdges he (hS e ⟨D.contractedEdges_subset he, hc⟩)

theorem not_crosses_arcSide (L : Lab) {i j : Fin (D.k L + 3)} (hij : i < j) :
    ∀ e ∈ contractedEdges 𝓛 Lab, ¬ Sym2.Crosses (D.arcSide L i j) e :=
  D.not_crosses_of_forall_isCyclicEdge fun g hg => by
    rw [D.cutEdgeSet_arcSide L hij] at hg
    rcases hg with rfl | rfl
    · exact D.isCyclicEdge_vertex L i
    · exact D.isCyclicEdge_vertex L j

/-- The side of a cut of the system is crossed by no contracted edge when neither end of its edge is
inserted. -/
theorem not_crosses_side {X : Set V} (hX : X ∈ 𝓛) {p q : StructuralVertex 𝓛 Lab} (hp : p.IsPort X)
    (hq : q.IsPort Xᶜ) (hpi : ¬ p.IsInserted) (hqi : ¬ q.IsInserted) :
    ∀ e ∈ contractedEdges 𝓛 Lab, ¬ Sym2.Crosses (structuralSide Lab 𝓛 X) e := by
  intro e he hc
  have hmem : e ∈ cutEdgeSet (structuralGraph 𝓛 Lab cyc) (structuralSide Lab 𝓛 X) :=
    ⟨D.contractedEdges_subset he, hc⟩
  rw [D.cutEdgeSet_side hX hp hq, Set.mem_singleton_iff] at hmem
  obtain ⟨Y, -, p', q', hp', hq', hins, rfl⟩ := he
  rcases Sym2.eq_iff.1 hmem with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact hpi hins
  · exact hqi hins

/-- When an end of the edge of a cut of the system is inserted, a contracted edge crosses its side. -/
theorem not_isInserted_of_not_crosses {X : Set V} (hX : X ∈ 𝓛) {p q : StructuralVertex 𝓛 Lab}
    (hp : p.IsPort X) (hq : q.IsPort Xᶜ)
    (hS : ∀ e ∈ contractedEdges 𝓛 Lab, ¬ Sym2.Crosses (structuralSide Lab 𝓛 X) e) :
    ¬ p.IsInserted ∧ ¬ q.IsInserted := by
  have hmem : s(p, q) ∈ cutEdgeSet (structuralGraph 𝓛 Lab cyc) (structuralSide Lab 𝓛 X) := by
    rw [D.cutEdgeSet_side hX hp hq]
    rfl
  have hp' : p.IsPort Xᶜᶜ := by rwa [compl_compl]
  exact ⟨fun hpi => hS _ ⟨X, hX, p, q, hp, hq, hpi, rfl⟩ hmem.2,
    fun hqi => hS _ ⟨Xᶜ, D.parallel.compl_mem X hX, q, p, hq, hp', hqi, Sym2.eq_swap⟩ hmem.2⟩

/-- A side of a labeled bundle, alone, is the side of a cut given by an arc of its cycle. -/
theorem exists_arcUnion_eq (hcov : ∀ (L : Lab) (v : V), ∃ i, v ∈ D.x L i) (L : Lab)
    (l : Fin (D.k L + 3)) :
    ∃ i j, i < j ∧ s(D.arcUnion L i j, (D.arcUnion L i j)ᶜ) = s(D.x L l, (D.x L l)ᶜ) := by
  by_cases hl : l = 0
  · subst hl
    let j : Fin (D.k L + 3) := ⟨D.k L + 2, by omega⟩
    refine ⟨0, j, by rw [Fin.lt_def]; simp [j], ?_⟩
    have harc : D.arcUnion L 0 j = (D.x L 0)ᶜ := by
      ext v
      constructor
      · rintro ⟨m, hm, -, hv⟩ hv0
        exact Set.disjoint_left.1 (disjoint_x (D := D) L hm.ne') hv hv0
      · intro hv
        obtain ⟨m, hm⟩ := hcov L v
        have hm0 : m ≠ 0 := fun h => hv (h ▸ hm)
        refine ⟨m, Fin.pos_iff_ne_zero.2 hm0, ?_, hm⟩
        rw [Fin.le_def]
        have := m.isLt
        simp only [j]
        omega
    rw [harc, compl_compl, Sym2.eq_swap]
  · have hl' : 0 < l.val := Nat.pos_of_ne_zero fun h => hl (Fin.ext h)
    let i : Fin (D.k L + 3) := ⟨l.val - 1, by omega⟩
    have hil : i < l := by
      rw [Fin.lt_def]
      simp only [i]
      omega
    refine ⟨i, l, hil, ?_⟩
    have harc : D.arcUnion L i l = D.x L l := by
      ext v
      constructor
      · rintro ⟨m, h₁, h₂, hv⟩
        have hm : m = l := by
          rw [Fin.lt_def] at h₁
          rw [Fin.le_def] at h₂
          simp only [i] at h₁
          ext
          omega
        exact hm ▸ hv
      · exact fun hv => ⟨l, hil, le_rfl, hv⟩
    rw [harc]

variable (hcov : ∀ (L : Lab) (v : V), ∃ i, v ∈ D.x L i)

theorem pullCut_comp_phi :
    pullCut (contractMk (contractedEdges 𝓛 Lab) ∘ D.phi hcov) =
      pullCut (D.phi hcov) ∘ pullCut (contractMk (contractedEdges 𝓛 Lab)) := by
  funext R
  simp only [pullCut, Function.comp_apply, Sym2.map_map]
  rfl

/-- **The cuts that `φ*` makes of the proper cuts of `Γ`** are those that it makes of the proper cuts of
`Γ'`: the cuts of the system and those of the arcs of the inserted cycles. The proper cuts of `Γ` give
the proper cuts of `Γ'` that no contracted edge crosses (`image_pullCut_contractMk_properCuts`): the
sides of the arcs, and the sides of the cuts of the system whose edge is not contracted. A cut of the
system whose edge is contracted is, on the side of the inserted vertex, a side of its labeled bundle,
which an arc of one side gives. -/
theorem image_pullCut_phi_gamma (c : ℝ) :
    pullCut (contractMk (contractedEdges 𝓛 Lab) ∘ D.phi hcov) ''
        (cPlant (gammaGraph 𝓛 Lab cyc) c).properCuts =
      {R | (∃ X ∈ 𝓛, R = s(X, Xᶜ)) ∨ ∃ (L : Lab) (i j : Fin (D.k L + 3)), i < j ∧
        R = s(D.arcUnion L i j, (D.arcUnion L i j)ᶜ)} := by
  rw [D.pullCut_comp_phi hcov, Set.image_comp, gammaGraph,
    image_pullCut_contractMk_properCuts D.contractedEdges_subset D.connected c,
    ← D.image_pullCut_phi hcov c]
  have hproper := D.properCuts_eq c
  -- The arcs.
  have harc : ∀ (L : Lab) (i j : Fin (D.k L + 3)), i < j →
      s(D.arcUnion L i j, (D.arcUnion L i j)ᶜ) ∈ pullCut (D.phi hcov) ''
        {R | ∃ X, (cPlant (structuralGraph 𝓛 Lab cyc) c).IsProperCut X ∧
          (∀ e ∈ contractedEdges 𝓛 Lab, ¬ Sym2.Crosses X e) ∧ R = s(X, Xᶜ)} := by
    intro L i j hij
    have hmem : s(D.arcSide L i j, (D.arcSide L i j)ᶜ) ∈
        (cPlant (structuralGraph 𝓛 Lab cyc) c).properCuts := by
      rw [hproper]
      exact Or.inr ⟨L, i, j, hij, rfl⟩
    exact ⟨_, ⟨_, WeightedGraph.mem_properCuts_iff.1 hmem, D.not_crosses_arcSide L hij, rfl⟩,
      by rw [pullCut_mk, D.preimage_arcSide]⟩
  ext R
  constructor
  · rintro ⟨_, ⟨X, hX, -, rfl⟩, rfl⟩
    exact ⟨_, ⟨X, hX, rfl⟩, rfl⟩
  · rintro ⟨_, hR, rfl⟩
    rw [hproper] at hR
    rcases hR with ⟨X, hX, rfl⟩ | ⟨L, i, j, hij, rfl⟩
    · obtain ⟨p, hp⟩ := StructuralVertex.exists_isPort (Lab := Lab) D.parallel hX
      obtain ⟨q, hq⟩ := StructuralVertex.exists_isPort (Lab := Lab) D.parallel
        (D.parallel.compl_mem X hX)
      rw [pullCut_mk, D.preimage_side hcov hX]
      -- A side of a labeled bundle, at an inserted end of the edge of the cut.
      have hins : ∀ {Y : Set V} {r : StructuralVertex 𝓛 Lab}, r.IsPort Y → r.IsInserted →
          s(Y, Yᶜ) ∈ pullCut (D.phi hcov) ''
            {R | ∃ X, (cPlant (structuralGraph 𝓛 Lab cyc) c).IsProperCut X ∧
              (∀ e ∈ contractedEdges 𝓛 Lab, ¬ Sym2.Crosses X e) ∧ R = s(X, Xᶜ)} := by
        intro Y r hr hri
        obtain ⟨L, l, rfl⟩ : ∃ (L : Lab) (l : Fin (D.k L + 3)), r = D.vertex L l :=
          ⟨_, D.exists_vertex (r.bundle_mem_of_isInserted hri)⟩
        obtain rfl := (D.vertex_isPort L l).eq_of_mem hr L.2
        obtain ⟨i, j, hij, he⟩ := D.exists_arcUnion_eq hcov L l
        rw [← he]
        exact harc _ i j hij
      by_cases hpi : p.IsInserted
      · exact hins hp hpi
      by_cases hqi : q.IsInserted
      · have := hins hq hqi
        rwa [compl_compl, Sym2.eq_swap] at this
      have hmem : s(structuralSide Lab 𝓛 X, (structuralSide Lab 𝓛 X)ᶜ) ∈
          (cPlant (structuralGraph 𝓛 Lab cyc) c).properCuts := by
        rw [hproper]
        exact Or.inl ⟨X, hX, rfl⟩
      exact ⟨_, ⟨_, WeightedGraph.mem_properCuts_iff.1 hmem, D.not_crosses_side hX hp hq hpi hqi,
        rfl⟩, by rw [pullCut_mk, D.preimage_side hcov hX]⟩
    · rw [pullCut_mk, D.preimage_arcSide]
      exact harc L i j hij

end Labeling

/-! ### The vertices of `Γ` -/

variable [Finite V] [Finite E] {G : WeightedGraph V E}

/-- **The centres of the labeled stars are fictitious** (`fictitious`), p. 301: no vertex is
attributed to a bundle with an internal t-cut, `ψ⁻¹(x_S) = ∅`. The theorem on cycle says that every
vertex of the cycle `G_S` is a side of the bundle. -/
theorem psi_preimage_eq_empty (hG : G.Connected) (hw : G.Positive) {B : Bundle (pSystem G)}
    (hB : B.1 ∈ labeledBundles G) : (isParallelSystem_pSystem G).psi ⁻¹' {B} = ∅ := by
  ext v
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
  intro hv
  obtain ⟨hBb, Z, hZ⟩ := hB
  have hsh := (cycle_theorem hG hw hBb hZ).2 ⟨shrink B.1 v, v, rfl⟩
  have hatt : Attributed ((isParallelSystem_pSystem G).psi v).1 v :=
    ((isParallelSystem_pSystem G).existsUnique_attributed v).choose_spec.1.2
  rw [hv] at hatt
  exact hatt _ hsh (Or.inl rfl)

theorem psi_notMem_labeledBundles (hG : G.Connected) (hw : G.Positive) (v : V) :
    ((isParallelSystem_pSystem G).psi v).1 ∉ labeledBundles G := fun h => by
  have := psi_preimage_eq_empty hG hw h
  rw [Set.eq_empty_iff_forall_notMem] at this
  exact this v rfl

/-- The map `φ = φ' ∘ ψ` from the vertices of `G` to those of `Γ`. -/
noncomputable def gammaPhi (hG : G.Connected) (hw : G.Positive) (v : V) :
    GammaVertex (pSystem G) (labeledBundles G) :=
  phiPrime ⟨((isParallelSystem_pSystem G).psi v).1, ((isParallelSystem_pSystem G).psi v).2,
    psi_notMem_labeledBundles hG hw v⟩

/-- **The map `φ'`** (`phi-prime`), p. 302: `φ'` brings the unlabeled bundles one-to-one onto the
vertices of `Γ` other than the new vertices `x_{[S,S']}`, and `ψ` brings the vertices of `G` to
unlabeled bundles, so that `φ = φ' ∘ ψ` is defined. -/
theorem phiPrime_injective_and_range_eq_compl_newVertices (hG : G.Connected) (hw : G.Positive) :
    Function.Injective (phiPrime (𝓛 := pSystem G) (Lab := labeledBundles G)) ∧
      Set.range (phiPrime (𝓛 := pSystem G) (Lab := labeledBundles G)) =
        (newVertices (pSystem G) (labeledBundles G))ᶜ ∧
      ∀ v, ((isParallelSystem_pSystem G).psi v).1 ∉ labeledBundles G :=
  ⟨phiPrime_injective (isParallelSystem_pSystem G), range_phiPrime (isParallelSystem_pSystem G),
    psi_notMem_labeledBundles hG hw⟩

end Dinitz1976
