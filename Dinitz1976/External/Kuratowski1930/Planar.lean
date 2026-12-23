module

public import PlaneGraphs.Cactus.Wedge

/-! # The Pontryagin-Kuratowski theorem, for cactus graphs

K. Kuratowski, "Sur le problème des courbes gauches en topologie", Fundamenta Mathematicae 15 (1930),
271-283, and L. S. Pontryagin, in an unpublished proof attributed to 1927: a finite graph with no
subdivision of `K₅` or of `K₃,₃` is planar.

The paper applies the theorem to a plant, a connected graph in which two distinct simple cycles share at
most one vertex, or equivalently in which every edge lies on at most one simple cycle: a cactus in the
sense of `SimpleGraph.IsCactus`. For these graphs the conclusion has a direct proof, a drawing built from
the cactus itself (`SimpleGraph.IsCactus.exists_isRegular`), which does not use the absence of the two
subdivisions.

* `External.Kuratowski1930.nonempty_planeDrawing`: a finite cactus has a straight-line plane drawing.
-/

@[expose] public section

namespace External.Kuratowski1930

/-- **The Pontryagin-Kuratowski theorem, for cactus graphs.** A finite cactus has a straight-line plane
drawing. This is the case of the theorem that the paper uses, for its plants. It is proved by the
direct construction of the paper's footnote 4, a drawing of the cactus inside a wedge, which needs no
hypothesis on subdivisions of `K₅` or `K₃,₃`. -/
theorem nonempty_planeDrawing {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G.IsCactus) :
    Nonempty G.PlaneDrawing :=
  let ⟨D, _⟩ := hG.exists_isRegular
  ⟨D⟩

end External.Kuratowski1930
