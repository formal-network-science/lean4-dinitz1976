module

public import Dinitz1976.Structural.Graph
public import Dinitz1976.Cycle.Weights

/-! # Section 5: the edges and the cuts of the structural graph

The structural graph `Γ'` has the edge of each cut of the system and the edges of the cycles inserted for
the labeled bundles. Its proper cuts are found from the sides that they have on it: the bundles on one
side of a cut of the system, and the part of `Γ'` behind an arc of an inserted cycle. One edge
of `Γ'` joins a side of the first kind to the rest, and two edges of one cycle join a side of the
second kind to the rest. -/

@[expose] public section

namespace Dinitz1976

universe u

variable {V : Type u} {𝓛 : Set (Set V)} {Lab : Set (Set (Set V))} {cyc : Set V → Set V → Prop}

/-- The data of the inserted cycles: the sides of each labeled bundle `L` in a cyclic order, in which
`cyc` relates the consecutive ones. -/
structure Labeling (𝓛 : Set (Set V)) (Lab : Set (Set (Set V))) (cyc : Set V → Set V → Prop) where
  parallel : IsParallelSystem 𝓛
  isBundle : ∀ L : Lab, IsBundle 𝓛 L.1
  k : Lab → ℕ
  x : ∀ L : Lab, Fin (k L + 3) → Set V
  injective : ∀ L, Function.Injective (x L)
  range_eq : ∀ L, Set.range (x L) = L.1
  adj_iff : ∀ L i j, i ≠ j →
    (cyc (x L i) (x L j) ↔ (SimpleGraph.cycleGraph (k L + 3)).Adj i j)

namespace StructuralVertex

theorem isBundle (p : StructuralVertex 𝓛 Lab) : IsBundle 𝓛 p.bundle := by
  cases p with
  | inl B => exact B.2.1
  | inr p => exact p.2.1

/-- The bundle at which a vertex of `Γ'` is, as a vertex of the structural tree. -/
def toBundle (p : StructuralVertex 𝓛 Lab) : Bundle 𝓛 := ⟨p.bundle, p.isBundle⟩

theorem IsPort.mem {Y : Set V} {p : StructuralVertex 𝓛 Lab} (h : p.IsPort Y) : Y ∈ p.bundle := by
  cases p with
  | inl B => exact h
  | inr p =>
    have h' : p.1.2 = Y := h
    exact h' ▸ p.2.2.2

theorem exists_isPort (h : IsParallelSystem 𝓛) {Y : Set V} (hY : Y ∈ 𝓛) :
    ∃ p : StructuralVertex 𝓛 Lab, p.IsPort Y := by
  have hB : IsBundle 𝓛 (branches 𝓛 Yᶜ) := Or.inl ⟨Yᶜ, h.compl_mem Y hY, rfl⟩
  have hYB : Y ∈ branches 𝓛 Yᶜ := Or.inl (compl_compl Y).symm
  by_cases hL : branches 𝓛 Yᶜ ∈ Lab
  · exact ⟨.inr ⟨(branches 𝓛 Yᶜ, Y), hB, hL, hYB⟩, rfl⟩
  · exact ⟨.inl ⟨branches 𝓛 Yᶜ, hB, hL⟩, hYB⟩

theorem IsPort.bundle_eq (h : IsParallelSystem 𝓛) {Y : Set V} {p : StructuralVertex 𝓛 Lab}
    (hp : p.IsPort Y) : p.bundle = branches 𝓛 Yᶜ := (h.eq_branches_of_mem p.isBundle hp.mem).2

/-- A cut ends at one vertex on each of its sides. -/
theorem IsPort.unique (h : IsParallelSystem 𝓛) {Y : Set V} {p q : StructuralVertex 𝓛 Lab}
    (hp : p.IsPort Y) (hq : q.IsPort Y) : p = q := by
  have hpq : p.bundle = q.bundle := (hp.bundle_eq h).trans (hq.bundle_eq h).symm
  rcases p with ⟨B, hB, hBL⟩ | ⟨⟨B, Z⟩, hB, hBL, hZ⟩ <;>
    rcases q with ⟨B', hB', hBL'⟩ | ⟨⟨B', Z'⟩, hB', hBL', hZ'⟩
  · have : B = B' := hpq
    subst this
    rfl
  · have : B = B' := hpq
    subst this
    exact absurd hBL' hBL
  · have : B = B' := hpq
    subst this
    exact absurd hBL hBL'
  · have h₁ : B = B' := hpq
    have h₂ : Z = Y := hp
    have h₃ : Z' = Y := hq
    subst h₁ h₂ h₃
    rfl

/-- At a labeled bundle, a vertex is the end of one cut. -/
theorem IsPort.eq_of_mem {Y Y' : Set V} {p : StructuralVertex 𝓛 Lab} (hp : p.IsPort Y)
    (hp' : p.IsPort Y') (hL : p.bundle ∈ Lab) : Y = Y' := by
  rcases p with ⟨B, hB, hBL⟩ | p
  · exact absurd hL hBL
  · exact (hp : p.1.2 = Y).symm.trans hp'

end StructuralVertex

/-- The vertices of `Γ'` on the side `X` of the cut `(X, Xᶜ)`. -/
def structuralSide (Lab : Set (Set (Set V))) (𝓛 : Set (Set V)) (X : Set V) :
    Set (StructuralVertex 𝓛 Lab) := {p | p.toBundle ∈ bundleSide 𝓛 X}

namespace Labeling

variable (D : Labeling 𝓛 Lab cyc)

include D

theorem x_mem (L : Lab) (i : Fin (D.k L + 3)) : D.x L i ∈ L.1 := D.range_eq L ▸ Set.mem_range_self i

/-- The vertex of `Γ'` inserted for the `i`-th side of the labeled bundle `L`. -/
def vertex (L : Lab) (i : Fin (D.k L + 3)) : StructuralVertex 𝓛 Lab :=
  .inr ⟨(L.1, D.x L i), D.isBundle L, L.2, D.x_mem L i⟩

theorem vertex_isPort (L : Lab) (i : Fin (D.k L + 3)) : (D.vertex L i).IsPort (D.x L i) := rfl

theorem bundle_vertex (L : Lab) (i : Fin (D.k L + 3)) : (D.vertex L i).bundle = L.1 := rfl

theorem vertex_injective (L : Lab) : Function.Injective (D.vertex L) := fun i j hij =>
  D.injective L ((D.vertex_isPort L i).eq_of_mem (hij ▸ D.vertex_isPort L j) L.2)

theorem exists_vertex {p : StructuralVertex 𝓛 Lab} (hp : p.bundle ∈ Lab) :
    ∃ i, p = D.vertex ⟨p.bundle, hp⟩ i := by
  rcases p with ⟨B, hB, hBL⟩ | ⟨⟨B, Y⟩, hB, hBL, hY⟩
  · exact absurd hp hBL
  · obtain ⟨i, hi⟩ : ∃ i, D.x ⟨B, hBL⟩ i = Y := by
      have := D.range_eq ⟨B, hBL⟩
      exact (Set.ext_iff.1 this Y).2 hY
    exact ⟨i, StructuralVertex.IsPort.unique D.parallel (Y := Y) rfl hi⟩

theorem adj_vertex (L : Lab) (i j : Fin (D.k L + 3)) :
    (structuralGraph 𝓛 Lab cyc).Adj (D.vertex L i) (D.vertex L j) ↔
      (SimpleGraph.cycleGraph (D.k L + 3)).Adj i j := by
  rw [structuralGraph, SimpleGraph.fromRel_adj]
  have port : ∀ i j, ¬ ∃ X ∈ 𝓛, (D.vertex L i).IsPort X ∧ (D.vertex L j).IsPort Xᶜ := by
    rintro i j ⟨X, hX, hi, hj⟩
    have h₁ := hi.bundle_eq D.parallel
    have h₂ := hj.bundle_eq D.parallel
    rw [compl_compl] at h₂
    exact (D.parallel.bundles_of_cut hX).1 (h₂.symm.trans h₁)
  constructor
  · rintro ⟨hne, (h | ⟨p, q, hp, hq, -, h⟩) | (h | ⟨p, q, hp, hq, -, h⟩)⟩
    · exact absurd h (port i j)
    · obtain rfl := Sum.inr_injective hp
      obtain rfl := Sum.inr_injective hq
      exact (D.adj_iff L i j fun he => hne (he ▸ rfl)).1 h
    · exact absurd h (port j i)
    · obtain rfl := Sum.inr_injective hp
      obtain rfl := Sum.inr_injective hq
      exact ((D.adj_iff L j i fun he => hne (he ▸ rfl)).1 h).symm
  · intro h
    exact ⟨fun he => h.ne (D.vertex_injective L he),
      Or.inl (Or.inr ⟨_, _, rfl, rfl, rfl, (D.adj_iff L i j h.ne).2 h⟩)⟩

/-- **The edges of `Γ'`**: the edge of a cut of the system, or an edge of an inserted cycle. -/
theorem edge_cases {p q : StructuralVertex 𝓛 Lab} (h : (structuralGraph 𝓛 Lab cyc).Adj p q) :
    (∃ X ∈ 𝓛, p.IsPort X ∧ q.IsPort Xᶜ) ∨
      ∃ (L : Lab) (i j : Fin (D.k L + 3)), p = D.vertex L i ∧ q = D.vertex L j ∧
        (SimpleGraph.cycleGraph (D.k L + 3)).Adj i j := by
  have cycle : ∀ p' q', p = .inr p' → q = .inr q' → p'.1.1 = q'.1.1 →
      ∃ (L : Lab) (i j : Fin (D.k L + 3)), p = D.vertex L i ∧ q = D.vertex L j ∧
        (SimpleGraph.cycleGraph (D.k L + 3)).Adj i j := by
    rintro ⟨⟨B, Y⟩, hB, hBL, hY⟩ ⟨⟨B', Y'⟩, hB', hBL', hY'⟩ rfl rfl he
    have he' : B = B' := he
    subst he'
    obtain ⟨i, hi⟩ := D.exists_vertex (p := .inr ⟨(B, Y), hB, hBL, hY⟩) hBL
    obtain ⟨j, hj⟩ := D.exists_vertex (p := .inr ⟨(B, Y'), hB', hBL', hY'⟩) hBL'
    refine ⟨⟨B, hBL⟩, i, j, hi, hj, ?_⟩
    rw [hi, hj] at h
    exact (D.adj_vertex _ i j).1 h
  have h' := h
  rw [structuralGraph, SimpleGraph.fromRel_adj] at h'
  rcases h' with ⟨-, (h | ⟨p', q', hp, hq, he, -⟩) | (⟨X, hX, hq, hp⟩ | ⟨p', q', hp, hq, he, -⟩)⟩
  · exact Or.inl h
  · exact Or.inr (cycle p' q' hp hq he)
  · exact Or.inl ⟨Xᶜ, D.parallel.compl_mem X hX, hp, by rwa [compl_compl]⟩
  · exact Or.inr (cycle q' p' hq hp he.symm)

theorem adj_of_isPort {X : Set V} (hX : X ∈ 𝓛) {p q : StructuralVertex 𝓛 Lab} (hp : p.IsPort X)
    (hq : q.IsPort Xᶜ) : (structuralGraph 𝓛 Lab cyc).Adj p q := by
  rw [structuralGraph, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl (Or.inl ⟨X, hX, hp, hq⟩)⟩
  rintro rfl
  have h₂ := hq.bundle_eq D.parallel
  rw [compl_compl] at h₂
  exact (D.parallel.bundles_of_cut hX).1 (h₂.symm.trans (hp.bundle_eq D.parallel))

/-- The edge of `Γ'` for the cut `(X, Xᶜ)` is the one between the vertices on its two sides. -/
theorem cutEdgeSet_side {X : Set V} (hX : X ∈ 𝓛) {p q : StructuralVertex 𝓛 Lab} (hp : p.IsPort X)
    (hq : q.IsPort Xᶜ) :
    cutEdgeSet (structuralGraph 𝓛 Lab cyc) (structuralSide Lab 𝓛 X) = {s(p, q)} := by
  have h := D.parallel
  have hXc := h.compl_mem X hX
  have hcut := cutEdgeSet_bundleSide h hX
  have hmem : ∀ a : StructuralVertex 𝓛 Lab, a ∈ structuralSide Lab 𝓛 X ↔
      a.toBundle ∈ bundleSide 𝓛 X := fun _ => Iff.rfl
  -- The bundles of `Xᶜ` and of `X` are on the side `X` and on the side `Xᶜ`.
  have hqX : q ∈ structuralSide Lab 𝓛 X := by
    have : q.toBundle = bundleOf hX := Subtype.ext (by
      have := hq.bundle_eq h
      rwa [compl_compl] at this)
    rw [hmem, this]
    change Xᶜ ∈ (bundleOf hX).orientation
    rw [orientation_bundleOf h]
    exact (h.compl_mem_tops_dart hX).prop
  have hpX : p ∉ structuralSide Lab 𝓛 X := by
    have : p.toBundle = bundleOf hXc := Subtype.ext (hp.bundle_eq h)
    rw [hmem, this]
    change ¬ Xᶜ ∈ (bundleOf hXc).orientation
    rw [orientation_bundleOf h, (h.isOrientation_dart hXc).compl_iff X hX, not_not]
    have := (h.compl_mem_tops_dart hXc).prop
    rwa [compl_compl] at this
  ext e
  constructor
  · rintro ⟨he, a, ha, b, hb, rfl⟩
    rcases D.edge_cases he with ⟨Y, hY, haY, hbY⟩ | ⟨L, i, j, rfl, rfl, -⟩
    · -- An edge of the structural tree that crosses the cut is that of the cut.
      have : s(a.toBundle, b.toBundle) ∈ cutEdgeSet (structuralTree 𝓛) (bundleSide 𝓛 X) := by
        refine ⟨?_, _, ha, _, hb, rfl⟩
        rw [SimpleGraph.mem_edgeSet, structuralTree_adj_iff h]
        exact ⟨Y, haY.mem, hbY.mem⟩
      rw [hcut, Set.mem_singleton_iff] at this
      have hab : a.toBundle = bundleOf hX ∧ b.toBundle = bundleOf hXc := by
        rcases Sym2.eq_iff.1 this with h' | ⟨h₁, -⟩
        · exact h'
        · refine absurd ha ?_
          rw [hmem, h₁]
          have : p.toBundle = bundleOf hXc := Subtype.ext (hp.bundle_eq h)
          rwa [← this]
      have h₁ : branches 𝓛 X = branches 𝓛 Yᶜ :=
        (congr_arg Subtype.val hab.1).symm.trans (haY.bundle_eq h)
      have h₂ : branches 𝓛 Xᶜ = branches 𝓛 Yᶜᶜ :=
        (congr_arg Subtype.val hab.2).symm.trans (hbY.bundle_eq h)
      obtain rfl := h.eq_of_branches_eq hX h₁ h₂
      rw [compl_compl] at hq
      have e₁ : a = q := haY.unique h hq
      have e₂ : b = p := hbY.unique h hp
      rw [Set.mem_singleton_iff, e₁, e₂, Sym2.eq_swap]
    · exact absurd ha hb
  · rintro rfl
    exact ⟨D.adj_of_isPort hX hp hq, q, hqX, p, hpX, Sym2.eq_swap⟩

/-- The vertices of `Γ'` at the vertex inserted for the `i`-th side of the labeled bundle `L`, or
behind it. -/
def behind (L : Lab) (i : Fin (D.k L + 3)) : Set (StructuralVertex 𝓛 Lab) :=
  {p | p ∈ structuralSide Lab 𝓛 (D.x L i) ∨ p = D.vertex L i}

/-- The part of `Γ'` behind the arc from `i + 1` to `j` of the cycle of the labeled bundle `L`. -/
def arcSide (L : Lab) (i j : Fin (D.k L + 3)) : Set (StructuralVertex 𝓛 Lab) :=
  {p | ∃ l, i < l ∧ l ≤ j ∧ p ∈ D.behind L l}

theorem vertex_notMem_side (L : Lab) (i j : Fin (D.k L + 3)) :
    D.vertex L i ∉ structuralSide Lab 𝓛 (D.x L j) := by
  have h := D.parallel
  have hj : D.x L j ∈ 𝓛 := (h.eq_branches_of_mem (D.isBundle L) (D.x_mem L j)).1
  intro hmem
  obtain ⟨hO, hB⟩ := (D.vertex L i).toBundle.isOrientation h
  have hx : D.x L j ∈ tops (D.vertex L i).toBundle.orientation := hB ▸ D.x_mem L j
  exact (hO.compl_iff _ hj).1 hmem hx.prop

theorem vertex_mem_arcSide (L : Lab) (i j l : Fin (D.k L + 3)) :
    D.vertex L l ∈ D.arcSide L i j ↔ i < l ∧ l ≤ j := by
  constructor
  · rintro ⟨l', h₁, h₂, h₃ | h₃⟩
    · exact absurd h₃ (D.vertex_notMem_side L l l')
    · rw [D.vertex_injective L h₃]
      exact ⟨h₁, h₂⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨l, h₁, h₂, Or.inr rfl⟩

/-- An edge of a cut of the system does not leave the part behind an inserted vertex. -/
theorem mem_behind_of_isPort (L : Lab) (i : Fin (D.k L + 3)) {X : Set V} (hX : X ∈ 𝓛)
    {p q : StructuralVertex 𝓛 Lab} (hp : p.IsPort X) (hq : q.IsPort Xᶜ) (hpi : p ∈ D.behind L i) :
    q ∈ D.behind L i := by
  have h := D.parallel
  set Y := D.x L i with hYdef
  have hY : Y ∈ 𝓛 := (h.eq_branches_of_mem (D.isBundle L) (D.x_mem L i)).1
  obtain ⟨q', hq'⟩ := StructuralVertex.exists_isPort (Lab := Lab) h (h.compl_mem Y hY)
  have hcut := D.cutEdgeSet_side hY (D.vertex_isPort L i) hq'
  have hadj := D.adj_of_isPort hX hp hq
  by_cases hcross : s(p, q) ∈ cutEdgeSet (structuralGraph 𝓛 Lab cyc) (structuralSide Lab 𝓛 Y)
  · -- It is the edge of the inserted vertex, and both of its ends are in the part.
    have hq'Y : q' ∈ structuralSide Lab 𝓛 Y := by
      have hmem : s(D.vertex L i, q') ∈ cutEdgeSet (structuralGraph 𝓛 Lab cyc)
          (structuralSide Lab 𝓛 Y) := hcut ▸ rfl
      have hc := hmem.2
      rw [← Sym2.Crosses, Sym2.crosses_mk] at hc
      have := D.vertex_notMem_side L i i
      tauto
    rw [hcut] at hcross
    rcases Sym2.eq_iff.1 hcross with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact Or.inl hq'Y
    · exact Or.inr rfl
  · have hiff : p ∈ structuralSide Lab 𝓛 Y ↔ q ∈ structuralSide Lab 𝓛 Y := by
      by_contra hcon
      exact hcross ⟨hadj, Sym2.crosses_mk.2 hcon⟩
    rcases hpi with hpi | rfl
    · exact Or.inl (hiff.1 hpi)
    · refine absurd ⟨hadj, ?_⟩ hcross
      have hXY : X = Y := hp.eq_of_mem (D.vertex_isPort L i) L.2
      subst hXY
      have : s(D.vertex L i, q) ∈ cutEdgeSet (structuralGraph 𝓛 Lab cyc)
          (structuralSide Lab 𝓛 Y) := by
        rw [hcut, hq.unique h hq']
        rfl
      exact this.2

/-- The part of `Γ'` behind an arc of an inserted cycle is joined to the rest by two edges of the
cycle. -/
theorem cutEdgeSet_arcSide (L : Lab) {i j : Fin (D.k L + 3)} (hij : i < j) :
    cutEdgeSet (structuralGraph 𝓛 Lab cyc) (D.arcSide L i j) =
      {s(D.vertex L i, D.vertex L (i + 1)), s(D.vertex L j, D.vertex L (j + 1))} := by
  have h := D.parallel
  have hcross : ∀ z, Sym2.Crosses (D.arcSide L i j) s(D.vertex L z, D.vertex L (z + 1)) ↔
      z = i ∨ z = j := by
    intro z
    rw [← crosses_arc_iff hij, Sym2.crosses_mk, Sym2.crosses_mk, vertex_mem_arcSide,
      vertex_mem_arcSide]
    rfl
  have hedge : ∀ z, s(D.vertex L z, D.vertex L (z + 1)) ∈ (structuralGraph 𝓛 Lab cyc).edgeSet :=
    fun z => (D.adj_vertex L z (z + 1)).2 (mem_edgeSet_cycleGraph z)
  ext e
  constructor
  · rintro ⟨he, hc⟩
    induction e using Sym2.ind with
    | h p q =>
      rcases D.edge_cases he with ⟨X, hX, hp, hq⟩ | ⟨L', i', j', rfl, rfl, hadj⟩
      · refine absurd ?_ (Sym2.crosses_mk.1 hc)
        constructor
        · rintro ⟨l, h₁, h₂, h₃⟩
          exact ⟨l, h₁, h₂, D.mem_behind_of_isPort L l hX hp hq h₃⟩
        · rintro ⟨l, h₁, h₂, h₃⟩
          exact ⟨l, h₁, h₂, D.mem_behind_of_isPort L l (h.compl_mem X hX) hq
            (by rwa [compl_compl]) h₃⟩
      · by_cases hL : L' = L
        · subst hL
          obtain ⟨z, hz⟩ := exists_eq_of_mem_cycleGraph (e := s(i', j')) hadj
          have hz' : s(D.vertex L' i', D.vertex L' j') = s(D.vertex L' z, D.vertex L' (z + 1)) := by
            have := congr_arg (Sym2.map (D.vertex L')) hz
            simpa using this
          rw [hz'] at hc ⊢
          rcases (hcross z).1 hc with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
        · -- The edges of the other cycles stay in one bundle, which is not `L`.
          refine absurd ?_ (Sym2.crosses_mk.1 hc)
          have key : ∀ a b l, D.vertex L' a ∈ D.behind L l → D.vertex L' b ∈ D.behind L l := by
            rintro a b l (h' | h')
            · exact Or.inl h'
            · exact absurd (Subtype.ext (congr_arg StructuralVertex.bundle h')) hL
          constructor
          · rintro ⟨l, h₁, h₂, h₃⟩
            exact ⟨l, h₁, h₂, key _ _ l h₃⟩
          · rintro ⟨l, h₁, h₂, h₃⟩
            exact ⟨l, h₁, h₂, key _ _ l h₃⟩
  · rintro (rfl | rfl)
    · exact ⟨hedge i, (hcross i).2 (Or.inl rfl)⟩
    · exact ⟨hedge j, (hcross j).2 (Or.inr rfl)⟩

end Labeling

end Dinitz1976
