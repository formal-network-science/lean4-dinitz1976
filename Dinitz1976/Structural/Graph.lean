module

public import Dinitz1976.Cycle.Theorem

/-! # Section 5: the structural graph

The structural graph `Γ'` of a system `𝓛` of parallel cuts, some of whose bundles are labeled, with a
relation `cyc` between the sides of the labeled bundles. A labeled bundle `S` is replaced by one vertex
`x_{S,S'}` for each edge `{x_S, x_S'}` of the structural tree, that is, for each cut of `S`, given by its
side that points away from `S`; two of these vertices are joined when `cyc` relates their sides. -/

@[expose] public section

namespace Dinitz1976

universe u v

variable {V : Type u} {E : Type v}

/-- The vertices of `Γ'`: the bundles that are not labeled, and, for each labeled bundle, the pairs of
this bundle and one of its sides. -/
def StructuralVertex (𝓛 : Set (Set V)) (Lab : Set (Set (Set V))) : Type u :=
  {B : Set (Set V) // IsBundle 𝓛 B ∧ B ∉ Lab} ⊕
    {p : Set (Set V) × Set V // IsBundle 𝓛 p.1 ∧ p.1 ∈ Lab ∧ p.2 ∈ p.1}

namespace StructuralVertex

variable {𝓛 : Set (Set V)} {Lab : Set (Set (Set V))}

/-- The bundle at which a vertex of `Γ'` is. -/
def bundle : StructuralVertex 𝓛 Lab → Set (Set V)
  | .inl B => B.1
  | .inr p => p.1.1

/-- The vertex of `Γ'` at which the edge of the cut `(Y, Yᶜ)` ends on the side of a bundle that has the
side `Y`: the bundle when it is not labeled, and the vertex inserted for `Y` when it is. -/
def IsPort (Y : Set V) : StructuralVertex 𝓛 Lab → Prop
  | .inl B => Y ∈ B.1
  | .inr p => p.1.2 = Y

end StructuralVertex

/-- The structural graph `Γ'`. Its edges are, for each cut `(X, Xᶜ)` of `𝓛`, the edge between the two
vertices at which this cut ends, and, for each labeled bundle, the edges between its vertices whose
sides `cyc` relates. -/
def structuralGraph (𝓛 : Set (Set V)) (Lab : Set (Set (Set V))) (cyc : Set V → Set V → Prop) :
    SimpleGraph (StructuralVertex 𝓛 Lab) :=
  SimpleGraph.fromRel fun p q =>
    (∃ X ∈ 𝓛, p.IsPort X ∧ q.IsPort Xᶜ) ∨
      ∃ p' q', p = .inr p' ∧ q = .inr q' ∧ p'.1.1 = q'.1.1 ∧ cyc p'.1.2 q'.1.2

/-- The labeled bundles of a graph: those with an internal t-cut. -/
def labeledBundles (G : WeightedGraph V E) : Set (Set (Set V)) :=
  {B | IsBundle (pSystem G) B ∧ ∃ Z, G.IsInternal B Z}

/-- The structural graph of `G`: the vertices of a labeled bundle `S` are joined as the vertices `x_R` are
in the cycle `G_S`, that is, when an edge of `G` joins their sides. -/
def structuralGraphOf (G : WeightedGraph V E) :
    SimpleGraph (StructuralVertex (pSystem G) (labeledBundles G)) :=
  structuralGraph (pSystem G) (labeledBundles G) fun Y Y' => (G.edgesBetween Y Y').Nonempty

variable [Finite V] [Finite E] {G : WeightedGraph V E}

/-- **The structural graph is a `ĉ`-plant** (`gamma`), p. 6: it is a plant, its cyclic edges are those of
the cycles inserted for the labeled bundles, and its other edges are those of the p-cuts. -/
theorem structuralGraphOf_isPlant (hG : G.Connected) (hw : G.Positive) :
    IsPlant (structuralGraphOf G) ∧
      ∀ p q, (structuralGraphOf G).Adj p q →
        (IsCyclicEdge (structuralGraphOf G) s(p, q) ↔ p.bundle = q.bundle) := by
  sorry

end Dinitz1976
