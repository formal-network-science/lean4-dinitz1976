module

public import Dinitz1976.Plants
public import Dinitz1976.External.Kuratowski1930.Planar
public import PlaneGraphs.Subdivision

/-! # Section 7: a plant is planar

The first steps of the proof of the theorem on circumference disposition in Section 7 (p. 304): a plant
has no part homeomorphic to `K₅` or `K₃,₃`, hence it is planar, by the Pontryagin-Kuratowski theorem;
footnote 4 adds that a plane realization can be obtained directly. A plane representation is read as a
straight-line plane drawing (`SimpleGraph.PlaneDrawing`), and a plant is a cactus in the sense of
`SimpleGraph.IsCactus` (`isPlant_iff_isCactus`). The cited theorem, in its case for cactus graphs
(`External.Kuratowski1930.nonempty_planeDrawing`), is proved by a direct construction (a drawing of the
cactus inside a wedge), and the drawing it gives is regular: no vertex and no edge lies inside a cycle. -/

@[expose] public section

namespace Dinitz1976

universe u

variable {W : Type u} {Γ : SimpleGraph W}

/-- A plant is a cactus in the sense of `SimpleGraph.IsCactus`. The definition of
`SimpleGraph.IsCactus` is property II of the paper, that an edge lies on at most one simple cycle, and
property I, the definition of a plant, is equivalent to it (`isPlant_iff_edgeInOneCycle`, of which
`SimpleGraph.isCactus_iff_subsingleton_inter` is the form in the package). -/
theorem isPlant_iff_isCactus : IsPlant Γ ↔ Γ.IsCactus :=
  isPlant_iff_edgeInOneCycle

/-- **A plant has no part homeomorphic to `K₅` or `K₃,₃`** (`no-kuratowski`), p. 304. The graphs `K₅` and
`K₃,₃` contain simple cycles that meet in more than one vertex. A subdivision of either in `Γ` gives two
distinct simple cycles of `Γ` with two common vertices
(`SimpleGraph.Subdivision.exists_isCycle_of_complete_or_bipartite`), which a plant does not have. -/
theorem IsPlant.isEmpty_subdivision (hΓ : IsPlant Γ) :
    IsEmpty (SimpleGraph.Subdivision (SimpleGraph.completeGraph (Fin 5)) Γ) ∧
      IsEmpty (SimpleGraph.Subdivision (completeBipartiteGraph (Fin 3) (Fin 3)) Γ) := by
  have h : ¬ (Nonempty (SimpleGraph.Subdivision (SimpleGraph.completeGraph (Fin 5)) Γ) ∨
      Nonempty (SimpleGraph.Subdivision (completeBipartiteGraph (Fin 3) (Fin 3)) Γ)) := by
    intro h
    obtain ⟨_, _, c, c', hc, hc', hne, hint⟩ :=
      SimpleGraph.Subdivision.exists_isCycle_of_complete_or_bipartite h
    exact hint (hΓ.2 c c' hc hc' hne)
  rw [not_or, not_nonempty_iff, not_nonempty_iff] at h
  exact h

/-- **A plant is planar** (`planar`), p. 304: a finite plant has a straight-line plane drawing. As in the
original, it follows from the absence of parts homeomorphic to `K₅` or `K₃,₃` (`IsPlant.isEmpty_subdivision`)
by the Pontryagin-Kuratowski theorem, here in its case for cactus graphs
(`External.Kuratowski1930.nonempty_planeDrawing`). -/
theorem IsPlant.nonempty_planeDrawing [Finite W] (hΓ : IsPlant Γ) : Nonempty Γ.PlaneDrawing :=
  External.Kuratowski1930.nonempty_planeDrawing (isPlant_iff_isCactus.1 hΓ)
    hΓ.isEmpty_subdivision.1 hΓ.isEmpty_subdivision.2

/-- **Footnote 4** (`fn4`), p. 304. A plane realization of the plant can also be obtained directly, while
it is constructed. The original says this of its plant `Γ`, which it constructs from the tree `Δ`, and gives
no details. The direct construction here applies to every finite plant: the package `PlaneGraphs` draws a
finite cactus inside a wedge (`SimpleGraph.IsCactus.exists_isRegular`). -/
theorem IsPlant.nonempty_planeDrawing_of_construction [Finite W] (hΓ : IsPlant Γ) :
    Nonempty Γ.PlaneDrawing :=
  let ⟨D, _⟩ := (isPlant_iff_isCactus.1 hΓ).exists_isRegular
  ⟨D⟩

end Dinitz1976
