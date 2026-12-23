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

variable [Finite V] [Finite E] {G : WeightedGraph V E}

/-- The least weight of a cut of `G_S` is that of `G` (`gs-weight`), p. 5. -/
theorem shrunkGraph_minWeight {B : Set (Set V)} (hB : IsBundle (pSystem G) B) (hne : B.Nonempty) :
    (shrunkGraph G B).minWeight = G.minWeight := by
  sorry

/-- **The images of the cuts of the bundle are the p-cuts of `G_S`** (`gs-pcuts`), p. 5. Each of them
separates one vertex `x_R` from the others, and `G_S` has no other p-cut. -/
theorem shrunkGraph_isPCut_iff {B : Set (Set V)} (hB : IsBundle (pSystem G) B) (hne : B.Nonempty)
    (P : Set (ShrunkVertex B)) :
    (shrunkGraph G B).IsPCut P ↔
      ∃ x : ShrunkVertex B, x.1 ∈ B ∧ (P = {x} ∨ P = {x}ᶜ) := by
  sorry

/-- **The images of the internal t-cuts of the bundle are the t-cuts of `G_S`** (`gs-tcuts`), p. 5. -/
theorem shrunkGraph_isTCut_iff {B : Set (Set V)} (hB : IsBundle (pSystem G) B) (hne : B.Nonempty) :
    (∀ P : Set (ShrunkVertex B), (shrunkGraph G B).IsTCut P ↔ G.IsInternal B (unshrink B P)) ∧
      ∀ Z, G.IsInternal B Z → ∃! P : Set (ShrunkVertex B), unshrink B P = Z := by
  sorry

omit [Finite V] in
/-- **Transversal internal t-cuts have transversal images** (`gs-transversal`), p. 5. -/
theorem transversal_unshrink {B : Set (Set V)} {P Q : Set (ShrunkVertex B)} :
    Transversal (unshrink B P) (unshrink B Q) ↔ Transversal P Q := by
  sorry

end Dinitz1976
