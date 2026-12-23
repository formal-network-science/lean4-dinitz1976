module

public import Dinitz1976.Internal
public import Dinitz1976.Parallel.Construction

/-! # Section 4: the graph `G_S` of a bundle -/

@[expose] public section

namespace Dinitz1976

universe u v

variable {V : Type u} {E : Type v}

/-- The graph `G` with its vertices merged by a map `f`: the edges and their weights are the same. The
edges between two given sets of vertices, and their total weight, are those of the graph in which the
parallel edges are merged and the loops deleted. -/
def WeightedGraph.mapVertices {V' : Type u} (G : WeightedGraph V E) (f : V → V') :
    WeightedGraph V' E where
  ends e := (G.ends e).map f
  weight := G.weight

/-- The set of vertices that is shrunk with `v` in the graph `G_S` of the bundle `B`: the side of `B`
that contains `v`, or `{v}` when `v` is attributed to `B`. -/
def shrink (B : Set (Set V)) (v : V) : Set V := {u | u = v ∨ ∃ Y ∈ B, v ∈ Y ∧ u ∈ Y}

/-- The vertices of `G_S`, given by the sets of vertices of `G` that are shrunk into them: the vertex
`x_R` of a cut `R` of the bundle is the side of `R` that points away from the bundle. -/
abbrev ShrunkVertex (B : Set (Set V)) : Type u := Set.range (shrink B)

/-- The graph `G_S` of the bundle `B`: each side of `B` is shrunk into one vertex. -/
def shrunkGraph (G : WeightedGraph V E) (B : Set (Set V)) : WeightedGraph (ShrunkVertex B) E :=
  G.mapVertices (Set.rangeFactorization (shrink B))

/-- The cut of `G` whose image in `G_S` is the cut `(P, Pᶜ)`. -/
def unshrink (B : Set (Set V)) (P : Set (ShrunkVertex B)) : Set V :=
  Set.rangeFactorization (shrink B) ⁻¹' P

variable {G : WeightedGraph V E} {B : Set (Set V)}

/-! ### Merging vertices -/

theorem WeightedGraph.edgesBetween_mapVertices {V' : Type u} (f : V → V') (P Q : Set V') :
    (G.mapVertices f).edgesBetween P Q = G.edgesBetween (f ⁻¹' P) (f ⁻¹' Q) := by
  ext e
  constructor
  · rintro ⟨p, hp, q, hq, he⟩
    change (G.ends e).map f = s(p, q) at he
    induction h : G.ends e using Sym2.ind with
    | h x y =>
      rw [h, Sym2.map_mk, Sym2.eq_iff] at he
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨x, hp, y, hq, h⟩
      · exact ⟨y, hp, x, hq, h.trans Sym2.eq_swap⟩
  · rintro ⟨x, hx, y, hy, he⟩
    exact ⟨f x, hx, f y, hy, by change (G.ends e).map f = _; rw [he]; rfl⟩

theorem WeightedGraph.between_mapVertices {V' : Type u} (f : V → V') (P Q : Set V') :
    (G.mapVertices f).between P Q = G.between (f ⁻¹' P) (f ⁻¹' Q) := by
  rw [between, edgesBetween_mapVertices]
  rfl

theorem shrunkGraph_between (P Q : Set (ShrunkVertex B)) :
    (shrunkGraph G B).between P Q = G.between (unshrink B P) (unshrink B Q) :=
  WeightedGraph.between_mapVertices _ P Q

theorem shrunkGraph_cutWeight (P : Set (ShrunkVertex B)) :
    (shrunkGraph G B).cutWeight P = G.cutWeight (unshrink B P) :=
  shrunkGraph_between P Pᶜ

theorem unshrink_nonempty {P : Set (ShrunkVertex B)} : (unshrink B P).Nonempty ↔ P.Nonempty :=
  Set.rangeFactorization_surjective.nonempty_preimage

theorem unshrink_injective : Function.Injective (unshrink B) :=
  Set.preimage_injective.2 Set.rangeFactorization_surjective

theorem unshrink_compl (P : Set (ShrunkVertex B)) : unshrink B Pᶜ = (unshrink B P)ᶜ := rfl

theorem unshrink_inter (P Q : Set (ShrunkVertex B)) :
    unshrink B (P ∩ Q) = unshrink B P ∩ unshrink B Q := rfl

/-! ### The cuts of `G` that part no side of the bundle -/

/-- The set `Z` parts no side of `B`: it is a union of the sets that are shrunk. -/
def Saturated (B : Set (Set V)) (Z : Set V) : Prop := ∀ Y ∈ B, Y ⊆ Z ∨ Y ⊆ Zᶜ

theorem shrink_eq_of_mem (hB : B.Pairwise Disjoint) {Y : Set V} (hY : Y ∈ B) {v : V} (hv : v ∈ Y) :
    shrink B v = Y := by
  ext u
  constructor
  · rintro (rfl | ⟨Y', hY', hvY', hu⟩)
    · exact hv
    · by_cases he : Y = Y'
      · exact he ▸ hu
      · exact absurd hvY' (Set.disjoint_left.1 (hB hY hY' he) hv)
  · exact fun hu => Or.inr ⟨Y, hY, hv, hu⟩

theorem saturated_unshrink (hB : B.Pairwise Disjoint) (P : Set (ShrunkVertex B)) :
    Saturated B (unshrink B P) := by
  intro Y hY
  have key : ∀ u ∈ Y, ∀ v ∈ Y, u ∈ unshrink B P → v ∈ unshrink B P := by
    intro u hu v hv hP
    have : Set.rangeFactorization (shrink B) v = Set.rangeFactorization (shrink B) u :=
      Subtype.ext ((shrink_eq_of_mem hB hY hv).trans (shrink_eq_of_mem hB hY hu).symm)
    change Set.rangeFactorization (shrink B) v ∈ P
    rwa [this]
  by_cases h : ∃ u ∈ Y, u ∈ unshrink B P
  · obtain ⟨u, hu, hP⟩ := h
    exact Or.inl fun v hv => key u hu v hv hP
  · push Not at h
    exact Or.inr h

theorem Saturated.exists_unshrink {Z : Set V} (h : Saturated B Z) :
    ∃ P : Set (ShrunkVertex B), unshrink B P = Z := by
  refine ⟨Set.rangeFactorization (shrink B) '' Z, ?_⟩
  ext u
  constructor
  · rintro ⟨z, hz, he⟩
    have hu : u ∈ shrink B z := by
      have he' : shrink B z = shrink B u := congr_arg Subtype.val he
      exact he' ▸ Or.inl rfl
    rcases hu with rfl | ⟨Y, hY, hzY, huY⟩
    · exact hz
    · exact ((h Y hY).resolve_right fun hc => hc hzY hz) huY
  · exact fun hu => ⟨u, hu, rfl⟩

theorem Saturated.compl {Z : Set V} (h : Saturated B Z) : Saturated B Zᶜ := fun Y hY => by
  rw [compl_compl]
  exact (h Y hY).symm

theorem IsParallelSystem.pairwise_disjoint {𝓛 : Set (Set V)} (h : IsParallelSystem 𝓛)
    (hB : IsBundle 𝓛 B) : B.Pairwise Disjoint := fun _ hX _ hY hne => h.disjoint_of_mem hB hX hY hne

theorem IsParallelSystem.saturated_of_mem {𝓛 : Set (Set V)} (h : IsParallelSystem 𝓛)
    (hB : IsBundle 𝓛 B) {X : Set V} (hX : X ∈ B) : Saturated B X := by
  intro Y hY
  by_cases he : Y = X
  · exact Or.inl he.subset
  · exact Or.inr (Set.subset_compl_iff_disjoint_right.2 (h.disjoint_of_mem hB hY hX he))

/-- A cut of the system that parts no side of a bundle is a cut of the bundle. -/
theorem IsParallelSystem.mem_of_saturated {𝓛 : Set (Set V)} (h : IsParallelSystem 𝓛)
    (hB : IsBundle 𝓛 B) {X : Set V} (hX : X ∈ 𝓛) (hs : Saturated B X) : X ∈ B ∨ Xᶜ ∈ B := by
  obtain ⟨O, hO, rfl⟩ := h.isBundle_iff.1 hB
  have key : ∀ X ∈ O, Saturated (tops O) X → X ∈ tops O := by
    intro X hX hs
    obtain ⟨Y, hY, hXY⟩ := hO.exists_tops h hX
    rcases hs Y hY with h' | h'
    · rwa [hXY.antisymm h']
    · obtain ⟨x, hx⟩ := h.nonempty X (hO.subset hX)
      exact absurd hx (h' (hXY hx))
  by_cases hXO : X ∈ O
  · exact Or.inl (key X hXO hs)
  · exact Or.inr (key Xᶜ ((hO.compl_iff X hX).2 hXO) hs.compl)

theorem unshrink_singleton (hB : B.Pairwise Disjoint) (x : ShrunkVertex B) (hx : x.1 ∈ B) :
    unshrink B {x} = x.1 := by
  ext v
  constructor
  · rintro (h : Set.rangeFactorization (shrink B) v = x)
    rw [← h]
    exact Or.inl rfl
  · exact fun hv => Subtype.ext (shrink_eq_of_mem hB hx hv)

theorem WeightedGraph.IsMinCut.shrunkGraph {P : Set (ShrunkVertex B)}
    (hP : G.IsMinCut (unshrink B P)) : (shrunkGraph G B).IsMinCut P := by
  refine ⟨unshrink_nonempty.1 hP.1, unshrink_nonempty.1 hP.2.1, fun Q hQ hQc => ?_⟩
  rw [shrunkGraph_cutWeight, shrunkGraph_cutWeight]
  exact hP.2.2 _ (unshrink_nonempty.2 hQ) (unshrink_nonempty.2 hQc)

variable [Finite V]

/-- The minimum cuts of `G_S` are the images of the minimum cuts of `G` that part no side of the
bundle. -/
theorem shrunkGraph_isMinCut_iff (hB : IsBundle (pSystem G) B) (hne : B.Nonempty)
    {P : Set (ShrunkVertex B)} : (shrunkGraph G B).IsMinCut P ↔ G.IsMinCut (unshrink B P) := by
  refine ⟨fun hP => ⟨unshrink_nonempty.2 hP.1, unshrink_nonempty.2 hP.2.1, fun Y hY hYc => ?_⟩,
    .shrunkGraph⟩
  have h := isParallelSystem_pSystem G
  obtain ⟨X, hX⟩ := hne
  have hXm : G.IsMinCut X := (h.eq_branches_of_mem hB hX).1.1
  obtain ⟨Q, rfl⟩ := (h.saturated_of_mem hB hX).exists_unshrink
  have h₁ := hP.2.2 Q (unshrink_nonempty.1 hXm.1) (unshrink_nonempty.1 hXm.2.1)
  rw [shrunkGraph_cutWeight, shrunkGraph_cutWeight] at h₁
  exact h₁.trans (hXm.2.2 Y hY hYc)

/-- The least weight of a cut of `G_S` is that of `G` (`gs-weight`), p. 299. The original does not state
it. It is implicit when the original calls the images of the cuts of the bundle the p-cuts of `G_S` (the
translation adds "(minimum)" to these p-cuts), and when it applies the lemma on a quadrangle in `G_S`
with the weight `c` of `G` (p. 300). -/
theorem shrunkGraph_minWeight (hB : IsBundle (pSystem G) B) (hne : B.Nonempty) :
    (shrunkGraph G B).minWeight = G.minWeight := by
  have h := isParallelSystem_pSystem G
  obtain ⟨X, hX⟩ := hne
  have hXm : G.IsMinCut X := (h.eq_branches_of_mem hB hX).1.1
  obtain ⟨Q, rfl⟩ := (h.saturated_of_mem hB hX).exists_unshrink
  rw [← hXm.cutWeight_eq, ← hXm.shrunkGraph.cutWeight_eq, shrunkGraph_cutWeight]

omit [Finite V] in
/-- **Transversal internal t-cuts have transversal images** (`gs-transversal`), p. 299. -/
theorem transversal_unshrink {P Q : Set (ShrunkVertex B)} :
    Transversal (unshrink B P) (unshrink B Q) ↔ Transversal P Q := by
  simp only [Transversal, ← unshrink_compl, ← unshrink_inter, unshrink_nonempty]

omit [Finite V] in
/-- A minimum cut transversal to one that parts no side of the bundle parts none either. -/
theorem Saturated.of_transversal (hB : IsBundle (pSystem G) B) [Finite V] {Z Y : Set V}
    (hZ : Saturated B Z) (hY : G.IsMinCut Y) (hZY : Transversal Z Y) : Saturated B Y := by
  intro X hX
  have hXp : G.IsPCut X := ((isParallelSystem_pSystem G).eq_branches_of_mem hB hX).1
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩ := hZY
  by_contra hcon
  rw [not_or, Set.not_subset, Set.not_subset] at hcon
  obtain ⟨⟨x, hx, hxY⟩, ⟨x', hx', hxY'⟩⟩ := hcon
  rw [Set.mem_compl_iff, not_not] at hxY'
  refine hXp.2 Y hY ⟨⟨x', hx', hxY'⟩, ⟨x, hx, hxY⟩, ?_⟩
  rcases hZ X hX with h | h
  · exact ⟨⟨c, fun hcX => hc.1 (h hcX), hc.2⟩, ⟨d, fun hdX => hd.1 (h hdX), hd.2⟩⟩
  · exact ⟨⟨a, fun haX => h haX ha.1, ha.2⟩, ⟨b, fun hbX => h hbX hb.1, hb.2⟩⟩

theorem shrunkGraph_isTCut_iff_isTCut (hB : IsBundle (pSystem G) B) (hne : B.Nonempty)
    {P : Set (ShrunkVertex B)} : (shrunkGraph G B).IsTCut P ↔ G.IsTCut (unshrink B P) := by
  have hdisj := (isParallelSystem_pSystem G).pairwise_disjoint hB
  constructor
  · rintro ⟨hP, Q, hQ, hPQ⟩
    exact ⟨(shrunkGraph_isMinCut_iff hB hne).1 hP, _, (shrunkGraph_isMinCut_iff hB hne).1 hQ,
      transversal_unshrink.2 hPQ⟩
  · rintro ⟨hP, Y, hY, hPY⟩
    obtain ⟨Q, rfl⟩ := ((saturated_unshrink hdisj P).of_transversal hB hY hPY).exists_unshrink
    exact ⟨hP.shrunkGraph, Q, hY.shrunkGraph, transversal_unshrink.1 hPY⟩

omit [Finite V] in
/-- A cut with one vertex on one side is parallel to every cut. -/
theorem not_transversal_singleton (x : V) (Y : Set V) : ¬ Transversal {x} Y := by
  rintro ⟨⟨a, rfl, ha⟩, ⟨b, rfl, hb⟩, -⟩
  exact hb ha

theorem isPCut_singleton_shrunkGraph (hB : IsBundle (pSystem G) B) (x : ShrunkVertex B)
    (hx : x.1 ∈ B) : (shrunkGraph G B).IsPCut {x} := by
  have h := isParallelSystem_pSystem G
  have hxm : G.IsMinCut x.1 := (h.eq_branches_of_mem hB hx).1.1
  rw [← unshrink_singleton (h.pairwise_disjoint hB) x hx] at hxm
  exact ⟨hxm.shrunkGraph, fun Y _ => not_transversal_singleton x Y⟩

/-- **The images of the cuts of the bundle are the p-cuts of `G_S`** (`gs-pcuts`), p. 299. Each of them
separates one vertex `x_R` from the others, and `G_S` has no other p-cut. -/
theorem shrunkGraph_isPCut_iff (hB : IsBundle (pSystem G) B) (hne : B.Nonempty)
    (P : Set (ShrunkVertex B)) :
    (shrunkGraph G B).IsPCut P ↔
      ∃ x : ShrunkVertex B, x.1 ∈ B ∧ (P = {x} ∨ P = {x}ᶜ) := by
  have h := isParallelSystem_pSystem G
  have hdisj := h.pairwise_disjoint hB
  constructor
  · intro hP
    have hPm := (shrunkGraph_isMinCut_iff hB hne).1 hP.1
    have hPp : G.IsPCut (unshrink B P) := hPm.isPCut_or_isTCut.resolve_right fun ht =>
      hP.not_isTCut ((shrunkGraph_isTCut_iff_isTCut hB hne).2 ht)
    have key : ∀ Q : Set (ShrunkVertex B), unshrink B Q ∈ B →
        ∃ x : ShrunkVertex B, x.1 ∈ B ∧ Q = {x} := by
      intro Q hQ
      obtain ⟨v, hv⟩ := h.nonempty _ (h.eq_branches_of_mem hB hQ).1
      have hv' := shrink_eq_of_mem hdisj hQ hv
      refine ⟨⟨unshrink B Q, v, hv'⟩, hQ, unshrink_injective ?_⟩
      rw [unshrink_singleton hdisj _ hQ]
    rcases h.mem_of_saturated hB hPp (saturated_unshrink hdisj P) with hX | hX
    · obtain ⟨x, hx, rfl⟩ := key P hX
      exact ⟨x, hx, Or.inl rfl⟩
    · obtain ⟨x, hx, he⟩ := key Pᶜ hX
      exact ⟨x, hx, Or.inr (by rw [← he, compl_compl])⟩
  · rintro ⟨x, hx, rfl | rfl⟩
    · exact isPCut_singleton_shrunkGraph hB x hx
    · exact isPCut_compl_iff.2 (isPCut_singleton_shrunkGraph hB x hx)

omit [Finite V] in
/-- A cut that is parallel to those of the system, and not one of them, parts no side of only one bundle:
that of the cuts that neighbor it. -/
theorem IsParallelSystem.eq_neighborsOf {𝓛 : Set (Set V)} (h : IsParallelSystem 𝓛) {Z : Set V}
    (hZ : Z.Nonempty) (hZc : Zᶜ.Nonempty) (hmem : Z ∉ 𝓛) (hpar : ∀ X ∈ 𝓛, ¬ Transversal Z X)
    (hB : IsBundle 𝓛 B) (hs : Saturated B Z) : B = neighborsOf 𝓛 Z := by
  obtain ⟨O, hO, rfl⟩ := h.isBundle_iff.1 hB
  rw [← h.tops_sidesWithin hZ hZc hmem hpar,
    hO.eq_of_subset (h.isOrientation_sidesWithin hZ hZc hmem hpar)]
  intro X hX
  obtain ⟨Y, hY, hXY⟩ := hO.exists_tops h hX
  exact ⟨hO.subset hX, (hs Y hY).imp hXY.trans hXY.trans⟩

/-- A t-cut is internal for the bundle none of whose sides it parts. -/
theorem isInternal_iff_saturated (hB : IsBundle (pSystem G) B) {Z : Set V} :
    G.IsInternal B Z ↔ G.IsTCut Z ∧ Saturated B Z := by
  have h := isParallelSystem_pSystem G
  constructor
  · rintro ⟨hZ, rfl⟩
    exact ⟨hZ, fun Y hY => hY.1⟩
  · rintro ⟨hZ, hs⟩
    exact ⟨hZ, h.eq_neighborsOf hZ.1.1 hZ.1.2.1 hZ.not_mem_pSystem hZ.not_transversal hB hs⟩

/-- **The images of the internal t-cuts of the bundle are the t-cuts of `G_S`** (`gs-tcuts`), p. 299. -/
theorem shrunkGraph_isTCut_iff (hB : IsBundle (pSystem G) B) (hne : B.Nonempty) :
    (∀ P : Set (ShrunkVertex B), (shrunkGraph G B).IsTCut P ↔ G.IsInternal B (unshrink B P)) ∧
      ∀ Z, G.IsInternal B Z → ∃! P : Set (ShrunkVertex B), unshrink B P = Z := by
  constructor
  · intro P
    rw [shrunkGraph_isTCut_iff_isTCut hB hne, isInternal_iff_saturated hB, and_iff_left]
    exact saturated_unshrink ((isParallelSystem_pSystem G).pairwise_disjoint hB) P
  · intro Z hZ
    obtain ⟨P, hP⟩ := ((isInternal_iff_saturated hB).1 hZ).2.exists_unshrink
    exact ⟨P, hP, fun Q hQ => unshrink_injective (hQ.trans hP.symm)⟩

end Dinitz1976
