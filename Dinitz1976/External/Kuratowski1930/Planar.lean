module

public import PlaneGraphs.Cactus.Wedge
public import PlaneGraphs.Subdivision

/-! # The Pontryagin-Kuratowski theorem, for cactus graphs

K. Kuratowski, "Sur le problème des courbes gauches en topologie", Fundamenta Mathematicae 15 (1930),
271-283, and L. S. Pontryagin, in an unpublished proof attributed to 1927: a finite graph with no
subdivision of `K₅` or of `K₃,₃` is planar.

The paper applies the theorem to a plant, a connected graph in which two distinct simple cycles share at
most one vertex, or equivalently in which every edge lies on at most one simple cycle: a cactus in the
sense of `SimpleGraph.IsCactus`. The statement here is that case, with the hypotheses of the theorem.
For cactus graphs the conclusion has a direct proof, a drawing of the cactus inside a wedge
(`SimpleGraph.IsCactus.exists_isRegular`), which does not use the absence of the two subdivisions.

* `External.Kuratowski1930.nonempty_planeDrawing`: a finite cactus with no subdivision of `K₅` or of
  `K₃,₃` has a straight-line plane drawing.
-/

@[expose] public section

namespace External.Kuratowski1930

/-- **The Pontryagin-Kuratowski theorem, for cactus graphs.** A finite cactus with no subdivision of
`K₅` and no subdivision of `K₃,₃` has a straight-line plane drawing. This is the theorem as the paper
applies it, to its plants. The proof is a direct construction (a drawing of the cactus inside a wedge,
`SimpleGraph.IsCactus.exists_isRegular`), which draws every finite cactus and so does not use the two
hypotheses on subdivisions: they are those of the theorem, which the paper checks for a plant. -/
theorem nonempty_planeDrawing {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G.IsCactus)
    (_h₅ : IsEmpty (SimpleGraph.Subdivision (SimpleGraph.completeGraph (Fin 5)) G))
    (_h₃₃ : IsEmpty (SimpleGraph.Subdivision (completeBipartiteGraph (Fin 3) (Fin 3)) G)) :
    Nonempty G.PlaneDrawing :=
  let ⟨D, _⟩ := hG.exists_isRegular
  ⟨D⟩

end External.Kuratowski1930
