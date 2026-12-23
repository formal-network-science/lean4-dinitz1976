module

public import Dinitz1976.Structural.Graph

/-! # Section 5: the tree `Δ'`

The paper constructs `Γ'` in two steps. The first inserts, for each labeled vertex `x_S` of the structural
tree `Δ` and each edge `{x_S, x_S'}`, a vertex `x_{S,S'}` on this edge near `x_S`, which gives a tree `Δ'`.
The second removes the stars of the labeled vertices, keeps the vertices `x_{S,S'}`, and joins those of
one star in a cycle. `structuralGraph` is defined directly; here is the tree `Δ'`, and the description of
`Γ'` by it. -/

@[expose] public section

namespace Dinitz1976

universe u

variable {V : Type u} {𝓛 : Set (Set V)} {Lab : Set (Set (Set V))} {cyc : Set V → Set V → Prop}

/-- The vertices of `Δ'`: the vertices `x_S` of `Δ`, and the vertices `x_{S,S'}`, each given by a labeled
bundle `S` and the side of `S` that the cut shared with `S'` has. -/
inductive InsertedVertex (𝓛 : Set (Set V)) (Lab : Set (Set (Set V))) : Type u
  | bundle (B : Bundle 𝓛)
  | inserted (B : Bundle 𝓛) (hB : B.1 ∈ Lab) (Y : Set V) (hY : Y ∈ B.1)

namespace InsertedVertex

/-- The bundle at which a vertex of `Δ'` is. -/
def toBundle : InsertedVertex 𝓛 Lab → Bundle 𝓛
  | bundle B => B
  | inserted B _ _ _ => B

/-- The vertex of `Δ'` at which the edge of the cut `(Y, Yᶜ)` ends on the side of a bundle that has the
side `Y`: the bundle when it is not labeled, and the vertex inserted for `Y` when it is. -/
def IsPort (Y : Set V) : InsertedVertex 𝓛 Lab → Prop
  | bundle B => B.1 ∉ Lab ∧ Y ∈ B.1
  | inserted _ _ Z _ => Z = Y

theorem IsPort.mem {Y : Set V} {a : InsertedVertex 𝓛 Lab} (h : a.IsPort Y) : Y ∈ a.toBundle.1 := by
  rcases a with B | ⟨B, hB, Z, hZ⟩
  · exact h.2
  · obtain rfl : Z = Y := h
    exact hZ

theorem exists_isPort {B : Bundle 𝓛} {Y : Set V} (hY : Y ∈ B.1) :
    ∃ a : InsertedVertex 𝓛 Lab, a.IsPort Y ∧ a.toBundle = B := by
  by_cases hL : B.1 ∈ Lab
  · exact ⟨.inserted B hL Y hY, rfl, rfl⟩
  · exact ⟨.bundle B, ⟨hL, hY⟩, rfl⟩

theorem IsPort.toBundle_eq (h : IsParallelSystem 𝓛) {Y : Set V} {a : InsertedVertex 𝓛 Lab}
    (ha : a.IsPort Y) (hY : Yᶜ ∈ 𝓛) : a.toBundle = bundleOf hY :=
  Subtype.ext (h.eq_branches_of_mem a.toBundle.2 ha.mem).2

/-- A cut ends at one vertex on each of its sides. -/
theorem IsPort.unique (h : IsParallelSystem 𝓛) {Y : Set V} {a b : InsertedVertex 𝓛 Lab}
    (ha : a.IsPort Y) (hb : b.IsPort Y) : a = b := by
  have hab : a.toBundle = b.toBundle := Subtype.ext
    ((h.eq_branches_of_mem a.toBundle.2 ha.mem).2.trans (h.eq_branches_of_mem b.toBundle.2 hb.mem).2.symm)
  rcases a with B | ⟨B, hB, Z, hZ⟩ <;> rcases b with B' | ⟨B', hB', Z', hZ'⟩ <;>
    obtain rfl : B = B' := hab
  · rfl
  · exact absurd hB' ha.1
  · exact absurd hB hb.1
  · obtain rfl : Z = Y := ha
    obtain rfl : Z' = Z := hb
    rfl

end InsertedVertex

/-- The graph `Δ'`. Its edges are, for each cut of `𝓛`, the edge between the two vertices at which it ends,
and the edge between each labeled bundle and each vertex inserted near it. An edge of `Δ` with one labeled
end becomes two edges in series, and one with two labeled ends three. -/
def insertedTree (𝓛 : Set (Set V)) (Lab : Set (Set (Set V))) : SimpleGraph (InsertedVertex 𝓛 Lab) :=
  SimpleGraph.fromRel fun a b =>
    (∃ X ∈ 𝓛, a.IsPort X ∧ b.IsPort Xᶜ) ∨ ∃ B hB Y hY, a = .bundle B ∧ b = .inserted B hB Y hY

namespace InsertedVertex

theorem edge_cases (h : IsParallelSystem 𝓛) {a b : InsertedVertex 𝓛 Lab}
    (hab : (insertedTree 𝓛 Lab).Adj a b) :
    (∃ X ∈ 𝓛, a.IsPort X ∧ b.IsPort Xᶜ) ∨
      ∃ B hB Y hY, (a = .bundle B ∧ b = .inserted B hB Y hY) ∨
        (a = .inserted B hB Y hY ∧ b = .bundle B) := by
  rw [insertedTree, SimpleGraph.fromRel_adj] at hab
  rcases hab with ⟨-, (hab | ⟨B, hB, Y, hY, hp⟩) | (⟨X, hX, hb, ha⟩ | ⟨B, hB, Y, hY, hp⟩)⟩
  · exact Or.inl hab
  · exact Or.inr ⟨B, hB, Y, hY, Or.inl hp⟩
  · exact Or.inl ⟨Xᶜ, h.compl_mem X hX, ha, by rwa [compl_compl]⟩
  · exact Or.inr ⟨B, hB, Y, hY, Or.inr hp.symm⟩

theorem adj_inserted (B : Bundle 𝓛) (hB : B.1 ∈ Lab) (Y : Set V) (hY : Y ∈ B.1) :
    (insertedTree 𝓛 Lab).Adj (.bundle B) (.inserted B hB Y hY) := by
  rw [insertedTree, SimpleGraph.fromRel_adj]
  exact ⟨by simp, Or.inl (Or.inr ⟨B, hB, Y, hY, rfl, rfl⟩)⟩

/-- The end of a cut on the side of `X` is on the side `Xᶜ` of the bundles. -/
theorem IsPort.notMem_bundleSide (h : IsParallelSystem 𝓛) {X : Set V} (hX : X ∈ 𝓛)
    {a : InsertedVertex 𝓛 Lab} (ha : a.IsPort X) : a.toBundle ∉ bundleSide 𝓛 X := by
  have hXc := h.compl_mem X hX
  rw [ha.toBundle_eq h hXc]
  change ¬ Xᶜ ∈ (bundleOf hXc).orientation
  rw [orientation_bundleOf h, (h.isOrientation_dart hXc).compl_iff X hX, not_not]
  have := (h.compl_mem_tops_dart hXc).prop
  rwa [compl_compl] at this

theorem IsPort.mem_bundleSide (h : IsParallelSystem 𝓛) {X : Set V} (hX : X ∈ 𝓛)
    {a : InsertedVertex 𝓛 Lab} (ha : a.IsPort Xᶜ) : a.toBundle ∈ bundleSide 𝓛 X := by
  have := ha.notMem_bundleSide h (h.compl_mem X hX)
  rwa [bundleSide_compl h hX, Set.notMem_compl_iff] at this

theorem adj_of_isPort (h : IsParallelSystem 𝓛) {X : Set V} (hX : X ∈ 𝓛) {a b : InsertedVertex 𝓛 Lab}
    (ha : a.IsPort X) (hb : b.IsPort Xᶜ) : (insertedTree 𝓛 Lab).Adj a b := by
  rw [insertedTree, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl (Or.inl ⟨X, hX, ha, hb⟩)⟩
  rintro rfl
  exact ha.notMem_bundleSide h hX (hb.mem_bundleSide h hX)

/-- The edge of a cut that joins the two sides of the cut `(X, Xᶜ)` is the edge of this cut. -/
theorem eq_compl_of_crosses (h : IsParallelSystem 𝓛) {X Y : Set V} (hY : Y ∈ 𝓛)
    {a b : InsertedVertex 𝓛 Lab} (ha : a.IsPort Y) (hb : b.IsPort Yᶜ)
    (haX : a.toBundle ∈ bundleSide 𝓛 X) (hbX : b.toBundle ∉ bundleSide 𝓛 X) : Y = Xᶜ := by
  have hYc := h.compl_mem Y hY
  have h₁ : Xᶜ ∈ dart 𝓛 Yᶜ := by
    have : Xᶜ ∈ a.toBundle.orientation := haX
    rwa [ha.toBundle_eq h hYc, orientation_bundleOf h] at this
  have h₂ : Xᶜ ∉ dart 𝓛 Yᶜᶜ := by
    have : Xᶜ ∉ b.toBundle.orientation := hbX
    rwa [hb.toBundle_eq h (h.compl_mem _ hYc), orientation_bundleOf h] at this
  rw [eq_compl_of_mem_dart h₁ h₂, compl_compl]

end InsertedVertex

open InsertedVertex

/-- **The graph `Δ'` is a tree** (`inserted-tree`), p. 301. -/
theorem IsParallelSystem.insertedTree_isTree (h : IsParallelSystem 𝓛) :
    (insertedTree 𝓛 Lab).IsTree := by
  have hΔ := h.structuralTree_isTree
  constructor
  · -- Each vertex is joined to its bundle, and the bundles of an edge of `Δ` by a path in `Δ'`.
    have hcenter : ∀ a : InsertedVertex 𝓛 Lab,
        (insertedTree 𝓛 Lab).Reachable a (.bundle a.toBundle) := by
      rintro (B | ⟨B, hB, Y, hY⟩)
      · rfl
      · exact (adj_inserted B hB Y hY).symm.reachable
    have hadj : ∀ B B' : Bundle 𝓛, (structuralTree 𝓛).Adj B B' →
        (insertedTree 𝓛 Lab).Reachable (.bundle B) (.bundle B') := by
      intro B B' hBB'
      obtain ⟨X, hX, hX'⟩ := (structuralTree_adj_iff h).1 hBB'
      obtain ⟨a, ha, rfl⟩ := InsertedVertex.exists_isPort (Lab := Lab) hX
      obtain ⟨b, hb, rfl⟩ := InsertedVertex.exists_isPort (Lab := Lab) hX'
      exact ((hcenter a).symm.trans
        (adj_of_isPort h (h.eq_branches_of_mem a.toBundle.2 hX).1 ha hb).reachable).trans (hcenter b)
    have hwalk : ∀ B B' : Bundle 𝓛, (insertedTree 𝓛 Lab).Reachable (.bundle B) (.bundle B') := by
      intro B B'
      obtain ⟨p⟩ := hΔ.connected B B'
      induction p with
      | nil => rfl
      | cons hBC _ ih => exact (hadj _ _ hBC).trans ih
    rw [SimpleGraph.connected_iff]
    exact ⟨fun a b => ((hcenter a).trans (hwalk _ _)).trans (hcenter b).symm,
      ⟨.bundle ⟨_, (exists_isBundle 𝓛).choose_spec⟩⟩⟩
  · -- Each edge is the only one between two sets of vertices.
    intro u C hC
    obtain ⟨e, he⟩ : ∃ e, e ∈ C.edges := by
      cases C with
      | nil => exact absurd rfl hC.ne_nil
      | cons h p => exact ⟨_, List.mem_cons_self⟩
    have hcyc : IsCyclicEdge (insertedTree 𝓛 Lab) e := ⟨_, C, hC, he⟩
    have port : ∀ X ∈ 𝓛, ∀ a b : InsertedVertex 𝓛 Lab, a.IsPort X → b.IsPort Xᶜ →
        ¬ IsCyclicEdge (insertedTree 𝓛 Lab) s(a, b) := by
      intro X hX a b ha hb
      refine not_isCyclicEdge_of_cutEdgeSet_eq_singleton (X := {c | c.toBundle ∈ bundleSide 𝓛 X}) ?_
      ext f
      constructor
      · rintro ⟨hf, c, hc, d, hd, rfl⟩
        rcases edge_cases h hf with ⟨Y, hY, hcY, hdY⟩ | ⟨B, hB, Y, hY, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · obtain rfl := eq_compl_of_crosses h hY hcY hdY hc hd
          rw [compl_compl] at hdY
          obtain rfl := hcY.unique h hb
          obtain rfl := hdY.unique h ha
          exact Sym2.eq_swap
        · exact absurd hc hd
        · exact absurd hc hd
      · rintro rfl
        exact ⟨adj_of_isPort h hX ha hb, b, hb.mem_bundleSide h hX, a, ha.notMem_bundleSide h hX,
          Sym2.eq_swap⟩
    have star : ∀ (B : Bundle 𝓛) (hB : B.1 ∈ Lab) (Y : Set V) (hY : Y ∈ B.1),
        ¬ IsCyclicEdge (insertedTree 𝓛 Lab) s(.bundle B, .inserted B hB Y hY) := by
      intro B hB Y hY
      have hp : (InsertedVertex.inserted B hB Y hY).IsPort Y := rfl
      have hY𝓛 : Y ∈ 𝓛 := (h.eq_branches_of_mem B.2 hY).1
      refine not_isCyclicEdge_of_cutEdgeSet_eq_singleton
        (X := {c | c.toBundle ∈ bundleSide 𝓛 Y ∨ c = .inserted B hB Y hY}) ?_
      ext f
      constructor
      · rintro ⟨hf, c, hc, d, hd, rfl⟩
        have hd' := not_or.1 hd
        rcases edge_cases h hf with ⟨Z, hZ, hcZ, hdZ⟩ | ⟨B', hB', Z, hZ, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · rcases hc with hc | rfl
          · obtain rfl := eq_compl_of_crosses h hZ hcZ hdZ hc hd'.1
            rw [compl_compl] at hdZ
            exact absurd (hdZ.unique h hp) hd'.2
          · obtain rfl : Y = Z := hcZ
            exact absurd (hdZ.mem_bundleSide h hY𝓛) hd'.1
        · rcases hc with hc | hc
          · exact absurd hc hd'.1
          · exact absurd hc (by simp)
        · rcases hc with hc | hc
          · exact absurd hc hd'.1
          · cases hc
            exact Sym2.eq_swap
      · rintro rfl
        exact ⟨adj_inserted B hB Y hY, .inserted B hB Y hY, Or.inr rfl, .bundle B,
          not_or.2 ⟨hp.notMem_bundleSide h hY𝓛, by simp⟩, Sym2.eq_swap⟩
    induction e using Sym2.ind with
    | h a b =>
      rcases edge_cases h (C.adj_of_mem_edges he) with
        ⟨X, hX, ha, hb⟩ | ⟨B, hB, Y, hY, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact port X hX a b ha hb hcyc
      · exact star B hB Y hY hcyc
      · exact star B hB Y hY (Sym2.eq_swap ▸ hcyc)

/-- The vertices of `Γ'` as vertices of `Δ'`. -/
def StructuralVertex.toInserted : StructuralVertex 𝓛 Lab → InsertedVertex 𝓛 Lab
  | .inl B => .bundle ⟨B.1, B.2.1⟩
  | .inr p => .inserted ⟨p.1.1, p.2.1⟩ p.2.2.1 p.1.2 p.2.2.2

/-- **The construction of `Γ'` from `Δ'`** (`gamma-construction`), p. 301. The vertices of `Γ'` are those of
`Δ'` other than the labeled ones. Its edges are the edges of `Δ'` between these, and the edges between
vertices inserted near one labeled vertex whose sides `cyc` relates. -/
theorem structuralGraph_from_insertedTree :
    Function.Injective (StructuralVertex.toInserted (𝓛 := 𝓛) (Lab := Lab)) ∧
      Set.range (StructuralVertex.toInserted (𝓛 := 𝓛) (Lab := Lab)) =
        {a | ¬ ∃ B : Bundle 𝓛, B.1 ∈ Lab ∧ a = .bundle B} ∧
      ∀ p q, (structuralGraph 𝓛 Lab cyc).Adj p q ↔
        (insertedTree 𝓛 Lab).Adj p.toInserted q.toInserted ∨
          p ≠ q ∧ ∃ p' q', p = .inr p' ∧ q = .inr q' ∧ p'.1.1 = q'.1.1 ∧
            (cyc p'.1.2 q'.1.2 ∨ cyc q'.1.2 p'.1.2) := by
  have hinj : Function.Injective (StructuralVertex.toInserted (𝓛 := 𝓛) (Lab := Lab)) := by
    rintro (⟨B, hB, hBL⟩ | ⟨⟨B, Y⟩, hB, hBL, hY⟩) (⟨B', hB', hBL'⟩ | ⟨⟨B', Y'⟩, hB', hBL', hY'⟩) he <;>
      cases he <;> rfl
  refine ⟨hinj, ?_, fun p q => ?_⟩
  · ext a
    constructor
    · rintro ⟨⟨B, hB, hBL⟩ | p, rfl⟩ ⟨B', hB', he⟩
      · cases he
        exact hBL hB'
      · cases he
    · intro ha
      rcases a with B | ⟨B, hB, Y, hY⟩
      · exact ⟨.inl ⟨B.1, B.2, fun hB => ha ⟨B, hB, rfl⟩⟩, rfl⟩
      · exact ⟨.inr ⟨(B.1, Y), B.2, hB, hY⟩, rfl⟩
  · have hport : ∀ (p : StructuralVertex 𝓛 Lab) (Y : Set V), p.toInserted.IsPort Y ↔ p.IsPort Y := by
      rintro (B | p) Y
      · exact and_iff_right B.2.2
      · exact Iff.rfl
    have hstar : ∀ p q : StructuralVertex 𝓛 Lab,
        ¬ ∃ B hB Y hY, p.toInserted = .bundle B ∧ q.toInserted = .inserted B hB Y hY := by
      rintro (⟨B, hB, hBL⟩ | p) q ⟨B', hB', Y, hY, he, -⟩
      · cases he
        exact hBL hB'
      · cases he
    rw [structuralGraph, insertedTree, SimpleGraph.fromRel_adj, SimpleGraph.fromRel_adj]
    simp only [hport, hstar, or_false, hinj.ne_iff]
    constructor
    · rintro ⟨hne, (h | ⟨p', q', hp, hq, he, hc⟩) | (h | ⟨q', p', hq, hp, he, hc⟩)⟩
      · exact Or.inl ⟨hne, Or.inl h⟩
      · exact Or.inr ⟨hne, p', q', hp, hq, he, Or.inl hc⟩
      · exact Or.inl ⟨hne, Or.inr h⟩
      · exact Or.inr ⟨hne, p', q', hp, hq, he.symm, Or.inr hc⟩
    · rintro (⟨hne, h | h⟩ | ⟨hne, p', q', hp, hq, he, hc | hc⟩)
      · exact ⟨hne, Or.inl (Or.inl h)⟩
      · exact ⟨hne, Or.inr (Or.inl h)⟩
      · exact ⟨hne, Or.inl (Or.inr ⟨p', q', hp, hq, he, hc⟩)⟩
      · exact ⟨hne, Or.inr (Or.inr ⟨q', p', hq, hp, he.symm, hc⟩)⟩

end Dinitz1976
