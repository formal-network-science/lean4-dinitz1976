module

public import Dinitz1976.Circumference.Planar
public import PlaneGraphs.Cactus.Contour.Main
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! # Section 7: the thickened drawing and its boundary polygon

P. 305 of the original. Let `τ` be a regular plane representation of the plant `Γ`. The arcs and the
vertices of `τ` are given a thickness: the original takes the closed `ε`-neighbourhood of `τ` for a
small `ε > 0`, and adds the inside of every simple cycle. The result is a closed polygonal region `Ω`,
"some curvature near the vertices neglected", bounded by a polygon `M` with one side for each cyclic
edge of `Γ` and two parallel sides for each non-cyclic edge. The polygon `M` is mapped homeomorphically
onto a circle `O`.

Here `τ` is a regular straight-line drawing `D` with its outer face walk `T`, and `M` is the contour
`D.contour T ε` of the package `PlaneGraphs`: it follows the outer face walk at distance `ε` on the
outer side, by the offset segment of each outer dart, parallel to its edge at distance `ε` on its right,
and, at each vertex, by the corner of the gap that the walk passes. At a gap of angle less than `π`, the
offset segments of its two edges meet in a corner point; at a gap of angle at least `π` (at a vertex of
degree one, for instance), they end at distance `ε` from the vertex and are joined by the arc of radius
`ε` around it. The arcs are the curvature near the vertices that the original neglects, and with each
arc replaced by its chord `M` is the polygon of the original. The region `Ω` is taken as `M` with its
inside, the closed region bounded by `M` (`thickRegion`). That this region is the closed
`ε`-neighbourhood of `τ` with the insides of the cycles, as the original defines `Ω`, is neither proved
nor used: the proof of the theorem needs only the region bounded by `M`. -/

@[expose] public noncomputable section

open Set SimpleGraph SimpleGraph.PlaneDrawing

namespace Dinitz1976

universe u

variable {W : Type u} {Γ : SimpleGraph W} [Finite W]

/-- The region `Ω`, taken as the closed region bounded by the contour `M = D.contour T ε` of the drawing
`D` along its outer face walk `T`: `M` with its inside. -/
def thickRegion (D : Γ.PlaneDrawing) (T : D.OuterTour) (ε : ℝ) : Set ℂ :=
  D.contour T ε ∪ (D.contour T ε).inside

/-- Each edge of a regular drawing of a plant is passed by the outer face walk once if it is
cyclic, and twice, once in each direction, if it is not. -/
theorem IsPlant.ncard_dart_eq (hΓ : IsPlant Γ) {D : Γ.PlaneDrawing} (hD : D.IsRegular)
    (T : D.OuterTour) {e : Sym2 W} (he : e ∈ Γ.edgeSet) :
    (IsCyclicEdge Γ e → {k | s((T.dart k).1, (T.dart k).2) = e}.ncard = 1) ∧
      (¬ IsCyclicEdge Γ e → {k | s((T.dart k).1, (T.dart k).2) = e}.ncard = 2) := by
  have hG := isPlant_iff_isCactus.1 hΓ
  induction e using Sym2.ind with | _ u v => ?_
  have huv : Γ.Adj u v := he
  -- The darts of the walk over `s(u, v)` are the outer darts among `(u, v)` and `(v, u)`.
  have hset : {k | s((T.dart k).1, (T.dart k).2) = s(u, v)} =
      T.dart ⁻¹' {d | (d = (u, v) ∨ d = (v, u)) ∧ D.IsOuterDart d.1 d.2} := by
    ext k
    simp only [mem_ofPred_eq, mem_preimage, Sym2.eq_iff]
    constructor
    · intro h
      refine ⟨?_, T.outer k⟩
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (Prod.ext h1 h2)
      · exact Or.inr (Prod.ext h1 h2)
    · rintro ⟨h | h, -⟩
      · exact Or.inl ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
      · exact Or.inr ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  have hsub : {d : W × W | (d = (u, v) ∨ d = (v, u)) ∧ D.IsOuterDart d.1 d.2} ⊆ range T.dart := by
    rintro d ⟨h | h, ho⟩ <;> subst h
    · exact T.surj u v huv ho
    · exact T.surj v u huv.symm ho
  rw [hset, ncard_preimage_of_injective_subset_range T.injective hsub]
  have hne : ((u, v) : W × W) ≠ (v, u) := fun h => huv.ne (congrArg Prod.fst h)
  constructor
  · -- A cyclic edge has one outer dart.
    rintro ⟨w, c, hc, hec⟩
    have hec' : s(v, u) ∈ c.edges := by rwa [Sym2.eq_swap]
    rcases hD.isOuterDart_or_isOuterDart hG huv with ho | ho
    · have hin := (hD.isOuterDart_iff_isInnerDart hG hc hec).1 ho
      convert ncard_singleton ((u, v) : W × W) using 2
      ext d
      simp only [mem_ofPred_eq, mem_singleton_iff]
      constructor
      · rintro ⟨h | rfl, h'⟩
        · exact h
        · exact absurd hin h'
      · rintro rfl
        exact ⟨Or.inl rfl, ho⟩
    · have hin := (hD.isOuterDart_iff_isInnerDart hG hc hec').1 ho
      convert ncard_singleton ((v, u) : W × W) using 2
      ext d
      simp only [mem_ofPred_eq, mem_singleton_iff]
      constructor
      · rintro ⟨rfl | h, h'⟩
        · exact absurd hin h'
        · exact h
      · rintro rfl
        exact ⟨Or.inr rfl, ho⟩
  · -- A non-cyclic edge is a bridge, with two outer darts.
    intro hc
    have hb : Γ.IsBridge s(u, v) := isBridge_of_not_isCyclicEdge he hc
    have hb' : Γ.IsBridge s(v, u) := by rwa [Sym2.eq_swap]
    convert ncard_pair hne using 2
    ext d
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · exact And.left
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, D.isOuterDart_of_isBridge hb⟩
      · exact ⟨Or.inr rfl, D.isOuterDart_of_isBridge hb'⟩

/-- The properties of the region `Ω` and its boundary polygon `M`, at a distance `ε` at which the
contour `M` has the properties `SimpleGraph.PlaneDrawing.ContourProperties`. -/
theorem IsPlant.thick_of_contourProperties (hΓ : IsPlant Γ) {D : Γ.PlaneDrawing}
    (hD : D.IsRegular) (T : D.OuterTour) {ε : ℝ} (hε : D.ContourProperties T ε) :
    IsClosed (thickRegion D T ε) ∧ frontier (thickRegion D T ε) = D.contour T ε ∧
      interior (thickRegion D T ε) = (D.contour T ε).inside ∧
      D.image ⊆ interior (thickRegion D T ε) ∧
      (∀ ⦃w : W⦄ (c : Γ.Walk w w), c.IsCycle → D.inside c ⊆ interior (thickRegion D T ε)) ∧
      Janiszewski.IsSimpleClosedCurve (D.contour T ε) ∧
      Nonempty (AddCircle (1 : ℝ) ≃ₜ D.contour T ε) ∧
      ∀ e ∈ Γ.edgeSet,
        (IsCyclicEdge Γ e → {k | s((T.dart k).1, (T.dart k).2) = e}.ncard = 1) ∧
          (¬ IsCyclicEdge Γ e → {k | s((T.dart k).1, (T.dart k).2) = e}.ncard = 2) := by
  have hJ := hε.isSimpleClosedCurve
  set M := D.contour T ε
  have hcl : closure M.inside = thickRegion D T ε := by
    rw [closure_eq_self_union_frontier, frontier_inside_of_isSimpleClosedCurve hJ, thickRegion,
      union_comm]
  -- A point of `M` is in the closure of the outside, so it is not interior to `Ω`.
  have hint : interior (thickRegion D T ε) = M.inside := by
    refine Subset.antisymm (fun z hz => ?_)
      (interior_maximal subset_union_right (isOpen_inside_of_isSimpleClosedCurve hJ))
    rcases (interior_subset hz : z ∈ thickRegion D T ε) with hzM | hzi
    · have hzo : z ∈ closure M.outside :=
        frontier_subset_closure ((frontier_outside_of_isSimpleClosedCurve hJ).symm ▸ hzM)
      obtain ⟨y, hy, hyo⟩ := mem_closure_iff.1 hzo _ isOpen_interior hz
      rcases interior_subset hy with h | h
      · exact absurd hyo ((disjoint_outside M).notMem_of_mem_left h)
      · exact absurd hyo ((disjoint_inside_outside M).notMem_of_mem_left h)
    · exact hzi
  have hclosed : IsClosed (thickRegion D T ε) := hcl ▸ isClosed_closure
  refine ⟨hclosed, ?_, hint, hint ▸ hε.image_subset_inside,
    fun w c hc => hint ▸ hε.inside_subset_inside c hc, hJ, ?_,
    fun e he => hΓ.ncard_dart_eq hD T he⟩
  · rw [frontier, hclosed.closure_eq, hint, thickRegion, union_sdiff_right,
      (disjoint_inside M).sdiff_eq_left]
  · obtain ⟨f, hf, hi, hfM⟩ := hε.exists_circle
    let e : Circle ≃ₜ range f :=
      (show Continuous (Equiv.ofInjective f hi) from hf.subtype_mk _).homeoOfEquivCompactToT2
    exact ⟨(AddCircle.homeomorphCircle one_ne_zero).trans (e.trans (Homeomorph.setCongr hfM))⟩

/-- **The thickened drawing and its boundary polygon** (`thick`), p. 305. Let `D` be a regular
drawing of the plant `Γ` and `T` its outer face walk. For every small `ε > 0`, the contour `M` at
distance `ε` has the properties `SimpleGraph.PlaneDrawing.ContourProperties`
(`SimpleGraph.PlaneDrawing.IsRegular.exists_contourProperties`), and the region `Ω`, `M` with its
inside, is closed; its interior contains the drawing and the insides of the cycles; its boundary is
`M`, a simple closed curve homeomorphic to the circle. The sides of `M` are the offset segments of the
darts of the outer face walk (`SimpleGraph.PlaneDrawing.contour`), parallel to their edges
(`SimpleGraph.PlaneDrawing.ContourProperties.offsetSeg_eq`): one for each cyclic edge and two for each
non-cyclic edge. The arcs of radius `ε` that join the offset segments at the gaps of angle at least
`π` are the curvature near the vertices that the original neglects.

The original's `Ω` is the closed `ε`-neighbourhood of the drawing with the insides of the cycles. Here
`Ω` is taken as the closed region bounded by `M` (`thickRegion`); its identification with that
neighbourhood is neither proved nor used. -/
theorem IsPlant.thick (hΓ : IsPlant Γ) {D : Γ.PlaneDrawing} (hD : D.IsRegular) (T : D.OuterTour) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → D.ContourProperties T ε ∧
      IsClosed (thickRegion D T ε) ∧ frontier (thickRegion D T ε) = D.contour T ε ∧
      interior (thickRegion D T ε) = (D.contour T ε).inside ∧
      D.image ⊆ interior (thickRegion D T ε) ∧
      (∀ ⦃w : W⦄ (c : Γ.Walk w w), c.IsCycle → D.inside c ⊆ interior (thickRegion D T ε)) ∧
      Janiszewski.IsSimpleClosedCurve (D.contour T ε) ∧
      Nonempty (AddCircle (1 : ℝ) ≃ₜ D.contour T ε) ∧
      ∀ e ∈ Γ.edgeSet,
        (IsCyclicEdge Γ e → {k | s((T.dart k).1, (T.dart k).2) = e}.ncard = 1) ∧
          (¬ IsCyclicEdge Γ e → {k | s((T.dart k).1, (T.dart k).2) = e}.ncard = 2) := by
  have : Nontrivial W := ⟨⟨(T.dart 0).1, (T.dart 0).2, T.ne 0⟩⟩
  obtain ⟨ε₀, hε₀, h⟩ := hD.exists_contourProperties (isPlant_iff_isCactus.1 hΓ) T
  exact ⟨ε₀, hε₀, fun ε hε hεε₀ =>
    ⟨h ε hε hεε₀, hΓ.thick_of_contourProperties hD T (h ε hε hεε₀)⟩⟩

end Dinitz1976
