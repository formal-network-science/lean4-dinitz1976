module

public import Dinitz1976.Circumference.Thick
public import PlaneGraphs.Topology.CrossCut

/-! # Section 7: a proper cut parts the region and its boundary polygon

P. 305 of the original: a proper cut of the plant `Γ` corresponds to a partition of the region `Ω`
into two connected parts, and so to a partition of its boundary polygon `M`, and of the circle `O`, into
two parts. The original gives no argument.

The partition is made by a cross-cut of `Ω` through the edges of the cut, from the package
`PlaneGraphs`: for a one-edge cut, whose edge is a bridge, the segment across the edge at its middle
(`SimpleGraph.PlaneDrawing.ContourProperties.crossCut_bridge`); for a two-edge cut, whose edges lie on
one simple cycle, an arc across the first edge, inside the cycle to the second edge, and across it
(`SimpleGraph.PlaneDrawing.ContourProperties.crossCut_cycle`). By the theorem on theta curves
(`Set.exists_split_inside_of_isSimpleClosedCurve`), it splits the inside of `M` into two connected
open sets, bounded by the cross-cut and one or the other of the two arcs into which its ends part `M`.
The cross-cut meets the drawing only in the middles of the cut edges, so the drawing of each side of
the cut, which is connected, lies in one part; near the middle of a cut edge the cross-cut is the line
perpendicular to the edge, so the two halves of the edge, and with them the two sides, lie in different
parts (`Complex.halfDisk_subset_or`). The segment from a vertex to each of its points on `M`, the end
of the offset segment of a dart of the outer face walk into the vertex, misses the cross-cut, so that
point lies on the arc of the part of the vertex. -/

@[expose] public noncomputable section

open Set Metric SimpleGraph SimpleGraph.PlaneDrawing ComplexConjugate

namespace Dinitz1976

universe u

variable {W : Type u} {Γ : SimpleGraph W} [Finite W]

/-- Every edge of a regular drawing of a plant is the edge of a dart of the outer face walk. -/
theorem IsPlant.exists_dart_eq (hΓ : IsPlant Γ) {D : Γ.PlaneDrawing} (hD : D.IsRegular)
    (T : D.OuterTour) {e : Sym2 W} (he : e ∈ Γ.edgeSet) :
    ∃ k, s((T.dart k).1, (T.dart k).2) = e := by
  induction e using Sym2.ind with | _ u v => ?_
  have huv : Γ.Adj u v := he
  rcases hD.isOuterDart_or_isOuterDart (isPlant_iff_isCactus.1 hΓ) huv with ho | ho
  · obtain ⟨k, hk⟩ := T.surj u v huv ho
    exact ⟨k, by rw [hk]⟩
  · obtain ⟨k, hk⟩ := T.surj v u huv.symm ho
    exact ⟨k, by rw [hk, Sym2.eq_swap]⟩

/-- The parts of the region and of its boundary that a cross-cut `L` makes, when `L` meets the drawing
only in the middles of the edges of the cut `(S, Sᶜ)`, misses the segment from the head of each dart of
the outer face walk to the end of its offset segment, and is, near the middle of one edge of the cut,
the line perpendicular to it. -/
theorem IsPlant.cut_parts_of_crossCut (hΓ : IsPlant Γ) {D : Γ.PlaneDrawing} (T : D.OuterTour)
    {ε : ℝ} (hε : D.ContourProperties T ε) {c : ℝ} {S : Set W} (hS : (cPlant Γ c).IsProperCut S)
    {L : Set ℂ} {p q : ℂ} (hL : IsArc L p q) (hLM : L ∩ D.contour T ε = {p, q})
    (hLin : L \ {p, q} ⊆ (D.contour T ε).inside)
    (hLimg : ∀ z ∈ L ∩ D.image, ∃ a ∈ S, ∃ b ∉ S, Γ.Adj a b ∧ z = midpoint ℝ (D.pos a) (D.pos b))
    (hmark : ∀ k, Disjoint L (segment ℝ (D.pos (T.dart k).2) (D.cornerIn ε (T.dart k).2 (T.dart k).1)))
    (hcross : ∃ a b, Γ.Adj a b ∧ (a ∈ S ↔ b ∉ S) ∧ ∃ ρ > 0,
      ∀ z ∈ ball (midpoint ℝ (D.pos a) (D.pos b)) ρ,
        (z ∈ L ↔ ((z - midpoint ℝ (D.pos a) (D.pos b)) * conj (D.pos b - D.pos a)).re = 0)) :
    ∃ (Ω₁ Ω₂ M₁ M₂ : Set ℂ),
      IsClosed Ω₁ ∧ IsClosed Ω₂ ∧ IsConnected Ω₁ ∧ IsConnected Ω₂ ∧
      Ω₁ ∪ Ω₂ = thickRegion D T ε ∧ Ω₁ ∩ Ω₂ = L ∧
      IsArc M₁ p q ∧ IsArc M₂ p q ∧ M₁ ∩ M₂ = {p, q} ∧ M₁ ∪ M₂ = D.contour T ε ∧
      M₁ ⊆ Ω₁ ∧ M₂ ⊆ Ω₂ ∧
      Γ.straightImageOn D.pos S ⊆ Ω₁ \ Ω₂ ∧ Γ.straightImageOn D.pos Sᶜ ⊆ Ω₂ \ Ω₁ ∧
      (∀ k, (T.dart k).2 ∈ S → D.cornerIn ε (T.dart k).2 (T.dart k).1 ∈ M₁ \ {p, q}) ∧
      ∀ k, (T.dart k).2 ∉ S → D.cornerIn ε (T.dart k).2 (T.dart k).1 ∈ M₂ \ {p, q} := by
  set M := D.contour T ε with hMdef
  have hJ := hε.isSimpleClosedCurve
  have hpM : p ∈ M := (show p ∈ L ∩ M by rw [hLM]; exact Or.inl rfl).2
  have hqM : q ∈ M := (show q ∈ L ∩ M by rw [hLM]; exact Or.inr rfl).2
  have hpL : p ∈ L := hL.left_mem
  have hqL : q ∈ L := hL.right_mem
  obtain ⟨A₁, A₂, D₁, D₂, hA₁, hA₂, hAI, hAU, hD₁o, hD₁c, hD₂o, hD₂c, hdisj, hDU, hf₁, hf₂⟩ :=
    exists_split_inside_of_isSimpleClosedCurve hJ hpM hqM hL hLin
  have hin : D.image ⊆ M.inside := hε.image_subset_inside
  have hsegimg : ∀ {u v : W}, Γ.Adj u v → segment ℝ (D.pos u) (D.pos v) ⊆ D.image :=
    fun h => D.seg_subset_image (e := s(_, _)) h
  -- The middle of an edge is not the point of a vertex, so the cross-cut misses the vertices.
  have hmid : ∀ {a b : W}, Γ.Adj a b → ∀ w, D.pos w ≠ midpoint ℝ (D.pos a) (D.pos b) := by
    intro a b hab w h
    by_cases hwa : w = a
    · subst hwa
      exact hab.ne (D.injective ((midpoint_eq_left_iff ℝ).1 h.symm))
    by_cases hwb : w = b
    · subst hwb
      exact hab.ne (D.injective ((midpoint_eq_right_iff ℝ).1 h.symm))
    exact D.notMem_segment hab hwa hwb (h ▸ midpoint_mem_segment _ _)
  have hposL : ∀ w, D.pos w ∉ L := fun w hw => by
    obtain ⟨a, -, b, -, hab, h⟩ := hLimg _ ⟨hw, D.pos_mem_image w⟩
    exact hmid hab w h
  -- The segment of an edge with both ends on one side misses the cross-cut.
  have hsegL : ∀ {u v : W}, Γ.Adj u v → (u ∈ S ↔ v ∈ S) →
      Disjoint (segment ℝ (D.pos u) (D.pos v)) L := by
    intro u v huv hS'
    refine disjoint_left.2 fun z hz hzL => ?_
    obtain ⟨a, ha, b, hb, hab, rfl⟩ := hLimg z ⟨hzL, hsegimg huv hz⟩
    have hne : s(u, v) ≠ s(a, b) := by
      intro h
      rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hb (hS'.1 ha)
      · exact hb (hS'.2 ha)
    obtain ⟨w, -, hw⟩ := D.segment_inter_subset huv hab hne ⟨hz, midpoint_mem_segment _ _⟩
    exact hmid hab w hw
  -- A connected set inside `M` and off the cross-cut lies in one part.
  have hpart : ∀ K : Set ℂ, IsPreconnected K → K ⊆ M.inside → Disjoint K L → K ⊆ D₁ ∨ K ⊆ D₂ :=
    fun K hK hKin hKL => hK.subset_or_subset hD₁o hD₂o hdisj (by
      rw [hDU]
      exact fun z hz => ⟨hKin hz, disjoint_left.1 hKL hz⟩)
  have hposD : ∀ w, D.pos w ∈ D₁ ∪ D₂ := fun w => hDU ▸ ⟨hin (D.pos_mem_image w), hposL w⟩
  -- Adjacent vertices on one side are in the same part.
  have hadj : ∀ {u v : W}, Γ.Adj u v → (u ∈ S ↔ v ∈ S) → (D.pos u ∈ D₁ ↔ D.pos v ∈ D₁) := by
    intro u v huv hS'
    rcases hpart _ (convex_segment _ _).isPreconnected ((hsegimg huv).trans hin) (hsegL huv hS')
      with h | h
    · exact ⟨fun _ => h (right_mem_segment _ _ _), fun _ => h (left_mem_segment _ _ _)⟩
    · exact ⟨fun h' => absurd (h (left_mem_segment _ _ _)) (hdisj.notMem_of_mem_left h'),
        fun h' => absurd (h (right_mem_segment _ _ _)) (hdisj.notMem_of_mem_left h')⟩
  -- Each side is connected without the edges of the cut, so it lies in one part.
  obtain ⟨hSn, hScn⟩ := WeightedGraph.IsProperCut.nonempty ((cPlant_connected c).2 hΓ.1) hS
  obtain ⟨hreach₁, hreach₂⟩ := (cPlant_isProperCut_iff c hSn hScn).1 hS
  have hsame : ∀ {u v : W}, Γ.Adj u v → s(u, v) ∉ cutEdgeSet Γ S → (u ∈ S ↔ v ∈ S) := by
    intro u v huv hnot
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · exact iff_of_true hu hv
    · exact absurd ⟨huv, u, hu, v, hv, rfl⟩ hnot
    · exact absurd ⟨huv, v, hv, u, hu, Sym2.eq_swap⟩ hnot
    · exact iff_of_false hu hv
  have hreach : ∀ {x y : W}, (Γ.deleteEdges (cutEdgeSet Γ S)).Reachable x y →
      (D.pos x ∈ D₁ ↔ D.pos y ∈ D₁) := by
    rintro x y ⟨w⟩
    induction w with
    | nil => exact Iff.rfl
    | cons h _ ih =>
      rw [SimpleGraph.deleteEdges_adj] at h
      exact (hadj h.1 (hsame h.1 h.2)).trans ih
  -- The two ends of the crossing edge are in different parts.
  obtain ⟨a, b, hab, haS, ρ, hρ, hball⟩ := hcross
  set m := midpoint ℝ (D.pos a) (D.pos b) with hmdef
  have hmL : m ∈ L := (hball m (mem_ball_self hρ)).2 (by rw [sub_self, zero_mul, Complex.zero_re])
  have hmin : m ∈ M.inside := hin (hsegimg hab (midpoint_mem_segment _ _))
  obtain ⟨ρ', hρ', hρ'in⟩ := Metric.isOpen_iff.1 (isOpen_inside_of_isSimpleClosedCurve hJ) m hmin
  have hρ₀ : 0 < min ρ ρ' := lt_min hρ hρ'
  have hhalf := Complex.halfDisk_subset_or hD₁o hD₂o hdisj hDU
    (frontier_subset_closure (by rw [hf₁]; exact Or.inl hmL))
    (frontier_subset_closure (by rw [hf₂]; exact Or.inl hmL)) hρ₀
    ((ball_subset_ball (min_le_right _ _)).trans hρ'in)
    (fun z hz => hball z (ball_subset_ball (min_le_left _ _) hz))
  have hedge : ∀ x, x = a ∨ x = b → ∀ s ∈ Ioo (0 : ℝ) 1,
      (D.pos x ∈ D₁ ↔ AffineMap.lineMap m (D.pos x) s ∈ D₁) := by
    intro x hx s hs
    have hxm : D.pos x ≠ m := hmid hab x
    have hxseg : D.pos x ∈ segment ℝ (D.pos a) (D.pos b) := hx.elim
      (fun h => h ▸ left_mem_segment _ _ _) (fun h => h ▸ right_mem_segment _ _ _)
    have hKseg : insert (D.pos x) (openSegment ℝ m (D.pos x)) ⊆ segment ℝ (D.pos a) (D.pos b) :=
      insert_subset hxseg ((openSegment_subset_segment _ _ _).trans
        ((convex_segment _ _).segment_subset (midpoint_mem_segment _ _) hxseg))
    have hKc : IsPreconnected (insert (D.pos x) (openSegment ℝ m (D.pos x))) :=
      (convex_openSegment _ _).isPreconnected.subset_closure (subset_insert _ _) (by
        rw [closure_openSegment]
        exact insert_subset (right_mem_segment _ _ _) (openSegment_subset_segment _ _ _))
    have hKL : Disjoint (insert (D.pos x) (openSegment ℝ m (D.pos x))) L := by
      refine disjoint_left.2 fun z hz hzL => ?_
      rcases hz with rfl | hz
      · exact hposL x hzL
      obtain ⟨a', -, b', -, hab', hz'⟩ := hLimg z ⟨hzL, hsegimg hab (hKseg (Or.inr hz))⟩
      by_cases he : s(a', b') = s(a, b)
      · have hzm : z = m := by
          rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hz'
          · rw [hz', midpoint_comm]
        exact hxm.symm (left_mem_openSegment_iff.1 (hzm ▸ hz))
      · obtain ⟨w, -, hw⟩ := D.segment_inter_subset hab' hab he
          ⟨hz' ▸ midpoint_mem_segment _ _, hKseg (Or.inr hz)⟩
        exact hmid hab' w (hw.trans hz')
    have hpt : AffineMap.lineMap m (D.pos x) s ∈ insert (D.pos x) (openSegment ℝ m (D.pos x)) :=
      Or.inr (openSegment_eq_image_lineMap ℝ m (D.pos x) ▸ ⟨s, hs, rfl⟩)
    rcases hpart _ hKc ((hKseg.trans (hsegimg hab)).trans hin) hKL with h | h
    · exact ⟨fun _ => h hpt, fun _ => h (mem_insert _ _)⟩
    · exact ⟨fun h' => absurd (h (mem_insert _ _)) (hdisj.notMem_of_mem_left h'),
        fun h' => absurd (h hpt) (hdisj.notMem_of_mem_left h')⟩
  have hsmall : ∀ y : ℂ, y ≠ m → ∃ s ∈ Ioo (0 : ℝ) 1, AffineMap.lineMap m y s ∈ ball m (min ρ ρ') := by
    intro y hy
    have hd : 0 < dist m y := dist_pos.2 hy.symm
    refine ⟨min ρ ρ' / (min ρ ρ' + dist m y), ⟨by positivity, ?_⟩, ?_⟩
    · rw [div_lt_one (by positivity)]
      linarith
    · rw [Metric.mem_ball, dist_lineMap_left, Real.norm_eq_abs, abs_of_pos (by positivity),
        div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
  have hre : ∀ (y : ℂ) (s : ℝ), ((AffineMap.lineMap m y s - m) * conj (D.pos b - D.pos a)).re =
      s * ((y - m) * conj (D.pos b - D.pos a)).re := by
    intro y s
    rw [← vsub_eq_sub (AffineMap.lineMap m y s), AffineMap.lineMap_vsub_left, vsub_eq_sub,
      Complex.real_smul, mul_assoc, Complex.re_ofReal_mul]
  have hnsq : 0 < Complex.normSq (D.pos b - D.pos a) :=
    Complex.normSq_pos.2 (sub_ne_zero.2 (D.injective.ne hab.ne.symm))
  have hreb : 0 < ((D.pos b - m) * conj (D.pos b - D.pos a)).re := by
    rw [hmdef, right_sub_midpoint, Complex.real_smul, mul_assoc, Complex.mul_conj,
      Complex.re_ofReal_mul, Complex.ofReal_re]
    exact mul_pos (by norm_num) hnsq
  have hrea : ((D.pos a - m) * conj (D.pos b - D.pos a)).re < 0 := by
    rw [hmdef, left_sub_midpoint, Complex.real_smul, mul_assoc, ← neg_sub (D.pos b) (D.pos a),
      neg_mul, Complex.mul_conj, mul_neg, Complex.neg_re, Complex.re_ofReal_mul, Complex.ofReal_re]
    have : (0 : ℝ) < ⅟2 * Complex.normSq (D.pos b - D.pos a) := mul_pos (by norm_num) hnsq
    linarith
  obtain ⟨sb, hsb, hzb⟩ := hsmall (D.pos b) (hmid hab b)
  obtain ⟨sa, hsa, hza⟩ := hsmall (D.pos a) (hmid hab a)
  have hzbP : AffineMap.lineMap m (D.pos b) sb ∈
      ball m (min ρ ρ') ∩ {z | 0 < ((z - m) * conj (D.pos b - D.pos a)).re} :=
    ⟨hzb, show 0 < _ by rw [hre]; exact mul_pos hsb.1 hreb⟩
  have hzaN : AffineMap.lineMap m (D.pos a) sa ∈
      ball m (min ρ ρ') ∩ {z | ((z - m) * conj (D.pos b - D.pos a)).re < 0} :=
    ⟨hza, show _ < 0 by rw [hre]; exact mul_neg_of_pos_of_neg hsa.1 hrea⟩
  have hdiff : ¬ (D.pos a ∈ D₁ ↔ D.pos b ∈ D₁) := by
    rw [hedge a (Or.inl rfl) sa hsa, hedge b (Or.inr rfl) sb hsb]
    rcases hhalf with ⟨hP, hN⟩ | ⟨hP, hN⟩
    · exact fun h => hdisj.notMem_of_mem_left (h.2 (hP hzbP)) (hN hzaN)
    · exact fun h => hdisj.notMem_of_mem_left (h.1 (hN hzaN)) (hP hzbP)
  -- The two sides, in the two parts.
  obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀⟩ : ∃ x₀ ∈ S, ∃ y₀ ∉ S, ¬ (D.pos x₀ ∈ D₁ ↔ D.pos y₀ ∈ D₁) := by
    by_cases ha : a ∈ S
    · exact ⟨a, ha, b, haS.1 ha, hdiff⟩
    · exact ⟨b, not_not.1 (mt haS.2 ha), a, ha, fun h => hdiff h.symm⟩
  have hS₁ : ∀ v ∈ S, (D.pos v ∈ D₁ ↔ D.pos x₀ ∈ D₁) := fun v hv =>
    hreach (hreach₁ v hv x₀ hx₀)
  have hS₂ : ∀ v ∉ S, (D.pos v ∈ D₁ ↔ D.pos y₀ ∈ D₁) := fun v hv =>
    hreach (hreach₂ v hv y₀ hy₀)
  -- The conclusion, for the part `E₁` of `S` and the part `E₂` of `Sᶜ`.
  have finish : ∀ E₁ E₂ B₁ B₂ : Set ℂ, IsOpen E₁ → IsConnected E₁ → IsOpen E₂ →
      IsConnected E₂ → Disjoint E₁ E₂ → E₁ ∪ E₂ = M.inside \ L → frontier E₁ = L ∪ B₁ →
      frontier E₂ = L ∪ B₂ → IsArc B₁ p q → IsArc B₂ p q → B₁ ∩ B₂ = {p, q} → B₁ ∪ B₂ = M →
      (∀ v ∈ S, D.pos v ∈ E₁) → (∀ v ∉ S, D.pos v ∈ E₂) →
      ∃ (Ω₁ Ω₂ M₁ M₂ : Set ℂ),
        IsClosed Ω₁ ∧ IsClosed Ω₂ ∧ IsConnected Ω₁ ∧ IsConnected Ω₂ ∧
        Ω₁ ∪ Ω₂ = thickRegion D T ε ∧ Ω₁ ∩ Ω₂ = L ∧
        IsArc M₁ p q ∧ IsArc M₂ p q ∧ M₁ ∩ M₂ = {p, q} ∧ M₁ ∪ M₂ = D.contour T ε ∧
        M₁ ⊆ Ω₁ ∧ M₂ ⊆ Ω₂ ∧
        Γ.straightImageOn D.pos S ⊆ Ω₁ \ Ω₂ ∧ Γ.straightImageOn D.pos Sᶜ ⊆ Ω₂ \ Ω₁ ∧
        (∀ k, (T.dart k).2 ∈ S → D.cornerIn ε (T.dart k).2 (T.dart k).1 ∈ M₁ \ {p, q}) ∧
        ∀ k, (T.dart k).2 ∉ S → D.cornerIn ε (T.dart k).2 (T.dart k).1 ∈ M₂ \ {p, q} := by
    intro E₁ E₂ B₁ B₂ hE₁o hE₁c hE₂o hE₂c hEd hEU hfE₁ hfE₂ hB₁ hB₂ hBI hBU hvE₁ hvE₂
    have hE₁in : E₁ ⊆ M.inside \ L := hEU ▸ subset_union_left
    have hE₂in : E₂ ⊆ M.inside \ L := hEU ▸ subset_union_right
    have hBM₁ : B₁ ⊆ M := hBU ▸ subset_union_left
    have hBM₂ : B₂ ⊆ M := hBU ▸ subset_union_right
    have hcl₁ : closure E₁ = E₁ ∪ (L ∪ B₁) := by rw [closure_eq_self_union_frontier, hfE₁]
    have hcl₂ : closure E₂ = E₂ ∪ (L ∪ B₂) := by rw [closure_eq_self_union_frontier, hfE₂]
    have hinM : ∀ {z}, z ∈ M.inside → z ∉ M := fun hz hzM =>
      (disjoint_inside M).notMem_of_mem_left hzM hz
    have hLsub : L ⊆ M ∪ M.inside := fun z hz => by
      by_cases hzpq : z ∈ ({p, q} : Set ℂ)
      · rcases hzpq with rfl | rfl
        exacts [Or.inl hpM, Or.inl hqM]
      · exact Or.inr (hLin ⟨hz, hzpq⟩)
    -- Two parts meet only in `L`.
    have hmeet : ∀ {E E' B B' : Set ℂ}, E ⊆ M.inside \ L → E' ⊆ M.inside \ L → Disjoint E E' →
        B ⊆ M → B' ⊆ M → B ∩ B' = {p, q} →
        (E ∪ (L ∪ B)) ∩ (E' ∪ (L ∪ B')) ⊆ L := by
      intro E E' B B' hE hE' hEE' hB hB' hBB' z ⟨hz, hz'⟩
      rcases hz with hz | hz | hz <;> rcases hz' with hz' | hz' | hz'
      · exact absurd hz' (hEE'.notMem_of_mem_left hz)
      · exact hz'
      · exact absurd (hB' hz') (hinM (hE hz).1)
      · exact hz
      · exact hz
      · exact hz
      · exact absurd (hB hz) (hinM (hE' hz').1)
      · exact hz'
      · have : z ∈ ({p, q} : Set ℂ) := hBB' ▸ ⟨hz, hz'⟩
        rcases this with rfl | rfl
        exacts [hpL, hqL]
    have hsegE : ∀ {E E' : Set ℂ}, IsOpen E → IsOpen E' → Disjoint E E' →
        E ∪ E' = M.inside \ L → ∀ {u v : W}, Γ.Adj u v → (u ∈ S ↔ v ∈ S) → D.pos u ∈ E →
        segment ℝ (D.pos u) (D.pos v) ⊆ E := by
      intro E E' hEo hE'o hEE' hEE'U u v huv hS' hu
      rcases (convex_segment _ _).isPreconnected.subset_or_subset hEo hE'o hEE' (by
          rw [hEE'U]
          exact fun z hz => ⟨hin (hsegimg huv hz), disjoint_left.1 (hsegL huv hS') hz⟩)
        with h | h
      · exact h
      · exact absurd (h (left_mem_segment _ _ _)) (hEE'.notMem_of_mem_left hu)
    have hmarkE : ∀ {E E' B : Set ℂ}, IsOpen E → IsOpen E' → Disjoint E E' →
        E ∪ E' = M.inside \ L → closure E = E ∪ (L ∪ B) → ∀ k, D.pos (T.dart k).2 ∈ E →
        D.cornerIn ε (T.dart k).2 (T.dart k).1 ∈ B \ {p, q} := by
      intro E E' B hEo hE'o hEE' hEE'U hclE k hv
      set v := (T.dart k).2
      set y := D.cornerIn ε (T.dart k).2 (T.dart k).1
      have hyM : y ∈ M := cornerIn_mem_contour ε k
      have hvin : D.pos v ∈ M.inside := hin (D.pos_mem_image v)
      have hvy : D.pos v ≠ y := fun h => hinM hvin (h ▸ hyM)
      have hKseg : insert (D.pos v) (openSegment ℝ (D.pos v) y) ⊆ segment ℝ (D.pos v) y :=
        insert_subset (left_mem_segment _ _ _) (openSegment_subset_segment _ _ _)
      have hKc : IsPreconnected (insert (D.pos v) (openSegment ℝ (D.pos v) y)) :=
        (convex_openSegment _ _).isPreconnected.subset_closure (subset_insert _ _)
          (by rw [closure_openSegment]; exact hKseg)
      have hKM : Disjoint (insert (D.pos v) (openSegment ℝ (D.pos v) y)) M := by
        refine disjoint_left.2 fun z hz hzM => ?_
        have hzy : z = y := by
          have : z ∈ segment ℝ (D.pos v) y ∩ M := ⟨hKseg hz, hzM⟩
          rwa [hε.segment_cornerIn_inter_contour k] at this
        subst hzy
        rcases hz with h | h
        · exact hvy h.symm
        · exact hvy (right_mem_openSegment_iff.1 h)
      have hKin := hKc.subset_inside hKM (mem_insert _ _) hvin
      have hKL : Disjoint (insert (D.pos v) (openSegment ℝ (D.pos v) y)) L :=
        ((hmark k).symm.mono_left hKseg)
      have hKE : insert (D.pos v) (openSegment ℝ (D.pos v) y) ⊆ E := by
        rcases hKc.subset_or_subset hEo hE'o hEE' (by
            rw [hEE'U]
            exact fun z hz => ⟨hKin hz, disjoint_left.1 hKL hz⟩) with h | h
        · exact h
        · exact absurd (h (mem_insert _ _)) (hEE'.notMem_of_mem_left hv)
      have hyL : y ∉ L := disjoint_right.1 (hmark k) (right_mem_segment _ _ _)
      have hycl : y ∈ closure E := closure_mono (fun z hz => hKE (Or.inr hz)) (by
        rw [closure_openSegment]; exact right_mem_segment _ _ _)
      rw [hclE] at hycl
      rcases hycl with h | h | h
      · exact absurd hyM (hinM ((hEE'U ▸ (subset_union_left : E ⊆ E ∪ E')) h).1)
      · exact absurd h hyL
      · exact ⟨h, fun hpq => hyL (hpq.elim (fun h' => h' ▸ hpL) fun h' => h' ▸ hqL)⟩
    have hE₁cl₂ : ∀ z ∈ E₁, z ∉ closure E₂ := by
      rw [hcl₂]
      rintro z hz (h | h | h)
      · exact hEd.notMem_of_mem_left hz h
      · exact (hE₁in hz).2 h
      · exact hinM (hE₁in hz).1 (hBM₂ h)
    have hE₂cl₁ : ∀ z ∈ E₂, z ∉ closure E₁ := by
      rw [hcl₁]
      rintro z hz (h | h | h)
      · exact hEd.notMem_of_mem_left h hz
      · exact (hE₂in hz).2 h
      · exact hinM (hE₂in hz).1 (hBM₁ h)
    refine ⟨closure E₁, closure E₂, B₁, B₂, isClosed_closure, isClosed_closure, hE₁c.closure,
      hE₂c.closure, ?_, ?_, hB₁, hB₂, hBI, hBU, ?_, ?_, ?_, ?_,
      fun k hk => hmarkE hE₁o hE₂o hEd hEU hcl₁ k (hvE₁ _ hk),
      fun k hk => hmarkE hE₂o hE₁o hEd.symm (union_comm E₁ E₂ ▸ hEU) hcl₂ k (hvE₂ _ hk)⟩
    · rw [hcl₁, hcl₂, thickRegion]
      ext z
      constructor
      · rintro ((hz | hz | hz) | (hz | hz | hz))
        · exact Or.inr (hE₁in hz).1
        · exact hLsub hz
        · exact Or.inl (hBM₁ hz)
        · exact Or.inr (hE₂in hz).1
        · exact hLsub hz
        · exact Or.inl (hBM₂ hz)
      · rintro (hz | hz)
        · rw [← hMdef, ← hBU] at hz
          rcases hz with h | h
          · exact Or.inl (Or.inr (Or.inr h))
          · exact Or.inr (Or.inr (Or.inr h))
        · by_cases hzL : z ∈ L
          · exact Or.inl (Or.inr (Or.inl hzL))
          · have : z ∈ E₁ ∪ E₂ := hEU ▸ ⟨hz, hzL⟩
            rcases this with h | h
            · exact Or.inl (Or.inl h)
            · exact Or.inr (Or.inl h)
    · rw [hcl₁, hcl₂]
      exact Subset.antisymm (hmeet hE₁in hE₂in hEd hBM₁ hBM₂ hBI)
        fun z hz => ⟨Or.inr (Or.inl hz), Or.inr (Or.inl hz)⟩
    · rw [hcl₁]
      exact fun z hz => Or.inr (Or.inr hz)
    · rw [hcl₂]
      exact fun z hz => Or.inr (Or.inr hz)
    · rintro z (⟨u, hu, rfl⟩ | ⟨u, v, hu, hv, huv, hz⟩)
      · exact ⟨subset_closure (hvE₁ u hu), hE₁cl₂ _ (hvE₁ u hu)⟩
      · have := hsegE hE₁o hE₂o hEd hEU huv (iff_of_true hu hv) (hvE₁ u hu) hz
        exact ⟨subset_closure this, hE₁cl₂ _ this⟩
    · rintro z (⟨u, hu, rfl⟩ | ⟨u, v, hu, hv, huv, hz⟩)
      · exact ⟨subset_closure (hvE₂ u hu), hE₂cl₁ _ (hvE₂ u hu)⟩
      · have := hsegE hE₂o hE₁o hEd.symm (union_comm E₁ E₂ ▸ hEU) huv (iff_of_false hu hv)
          (hvE₂ u hu) hz
        exact ⟨subset_closure this, hE₂cl₁ _ this⟩
  rcases em (D.pos x₀ ∈ D₁) with h | h
  · exact finish D₁ D₂ A₁ A₂ hD₁o hD₁c hD₂o hD₂c hdisj hDU hf₁ hf₂ hA₁ hA₂ hAI hAU
      (fun v hv => (hS₁ v hv).2 h)
      (fun v hv => ((hposD v).resolve_left fun h' => hxy₀ ⟨fun _ => (hS₂ v hv).1 h', fun _ => h⟩))
  · have hy : D.pos y₀ ∈ D₁ := by
      by_contra hy
      exact hxy₀ ⟨fun h' => absurd h' h, fun h' => absurd h' hy⟩
    exact finish D₂ D₁ A₂ A₁ hD₂o hD₂c hD₁o hD₁c hdisj.symm (union_comm D₁ D₂ ▸ hDU) hf₂ hf₁ hA₂ hA₁
      (inter_comm A₁ A₂ ▸ hAI) (union_comm A₁ A₂ ▸ hAU)
      (fun v hv => (hposD v).resolve_left fun h' => h ((hS₁ v hv).1 h'))
      (fun v hv => (hS₂ v hv).2 hy)

/-- **A proper cut parts the region and its boundary polygon** (`cut-parts`), p. 305. Let `D` be a
regular drawing of the plant `Γ`, `T` its outer face walk, and `ε > 0` small, so that the contour `M`
at distance `ε` has the properties `SimpleGraph.PlaneDrawing.ContourProperties`. For every proper cut
`(S, Sᶜ)` of `Γ`, a cross-cut `L` from `p` to `q` through the edges of the cut parts the region `Ω`
(`thickRegion`) into two closed connected parts `Ω₁` and `Ω₂` that meet in `L`, which contain the
drawings of `S` and of `Sᶜ`, and parts `M` into two arcs `M₁ ⊆ Ω₁` and `M₂ ⊆ Ω₂` from `p` to `q`,
which carry the points of `M` at the vertices of `S` and of `Sᶜ`. The points of `M` at a vertex `v` are
the corners of the gaps of `v` that the outer face walk passes, the ends
(`SimpleGraph.PlaneDrawing.cornerIn`) of the offset segments of the darts of the walk into `v`: all of
them lie on the arc of the side of `v`, as the original presumes when it keeps one arbitrary point of
each vertex. The original states the partition without an argument. -/
theorem IsPlant.cut_parts (hΓ : IsPlant Γ) {D : Γ.PlaneDrawing} (hD : D.IsRegular) (T : D.OuterTour)
    {ε : ℝ} (hε : D.ContourProperties T ε) {c : ℝ} {S : Set W} (hS : (cPlant Γ c).IsProperCut S) :
    ∃ (L Ω₁ Ω₂ M₁ M₂ : Set ℂ) (p q : ℂ), IsArc L p q ∧
      IsClosed Ω₁ ∧ IsClosed Ω₂ ∧ IsConnected Ω₁ ∧ IsConnected Ω₂ ∧
      Ω₁ ∪ Ω₂ = thickRegion D T ε ∧ Ω₁ ∩ Ω₂ = L ∧
      IsArc M₁ p q ∧ IsArc M₂ p q ∧ M₁ ∩ M₂ = {p, q} ∧ M₁ ∪ M₂ = D.contour T ε ∧
      M₁ ⊆ Ω₁ ∧ M₂ ⊆ Ω₂ ∧
      Γ.straightImageOn D.pos S ⊆ Ω₁ \ Ω₂ ∧ Γ.straightImageOn D.pos Sᶜ ⊆ Ω₂ \ Ω₁ ∧
      (∀ k, (T.dart k).2 ∈ S → D.cornerIn ε (T.dart k).2 (T.dart k).1 ∈ M₁ \ {p, q}) ∧
      ∀ k, (T.dart k).2 ∉ S → D.cornerIn ε (T.dart k).2 (T.dart k).1 ∈ M₂ \ {p, q} := by
  -- The middle of an edge of the cut is that of an edge from `S` to `Sᶜ`.
  have hcutmid : ∀ {a b : W}, s(a, b) ∈ cutEdgeSet Γ S → ∃ x ∈ S, ∃ y ∉ S, Γ.Adj x y ∧
      midpoint ℝ (D.pos a) (D.pos b) = midpoint ℝ (D.pos x) (D.pos y) := by
    rintro a b ⟨hab, x, hx, y, hy, h⟩
    refine ⟨x, hx, y, hy, (h ▸ hab : s(x, y) ∈ Γ.edgeSet), ?_⟩
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact midpoint_comm _ _
  have hcutiff : ∀ {a b : W}, s(a, b) ∈ cutEdgeSet Γ S → (a ∈ S ↔ b ∉ S) := by
    rintro a b ⟨-, x, hx, y, hy, h⟩
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact iff_of_true hx hy
    · exact iff_of_false (fun h => hy h) (not_not.2 hx)
  rcases (hΓ.isProperCut_iff c S).1 hS with ⟨e, hcyc, he⟩ | ⟨e, f, u, C, hef, hC, heC, hfC, hS2⟩
  · -- A one-edge cut: the cross-cut across the bridge at its middle.
    have heS : e ∈ cutEdgeSet Γ S := by rw [he]; exact mem_singleton e
    obtain ⟨hedge, x, hx, y, hy, rfl⟩ := heS
    have hxy : Γ.Adj x y := hedge
    obtain ⟨hLa, hLM, hLin, hLimg, hmark, hloc⟩ :=
      hε.crossCut_bridge hxy
        ((isBridge_iff_forall_cycle_notMem hxy).2 fun w c hc hmem => hcyc ⟨w, c, hc, hmem⟩)
    obtain ⟨Ω₁, Ω₂, M₁, M₂, h⟩ := hΓ.cut_parts_of_crossCut T hε hS hLa hLM hLin (fun z hz => by
        rw [hLimg] at hz
        exact ⟨x, hx, y, hy, hxy, hz⟩) hmark ⟨x, y, hxy, iff_of_true hx hy, hloc⟩
    exact ⟨_, Ω₁, Ω₂, M₁, M₂, _, _, hLa, h⟩
  · -- A two-edge cut: the cross-cut across the two edges and inside their cycle.
    obtain ⟨j, hj⟩ := hΓ.exists_dart_eq hD T (C.edges_subset_edgeSet heC)
    obtain ⟨k, hk⟩ := hΓ.exists_dart_eq hD T (C.edges_subset_edgeSet hfC)
    have hjS : s((T.dart j).1, (T.dart j).2) ∈ cutEdgeSet Γ S := by
      rw [hj, hS2]
      exact Or.inl rfl
    have hkS : s((T.dart k).1, (T.dart k).2) ∈ cutEdgeSet Γ S := by
      rw [hk, hS2]
      exact Or.inr rfl
    obtain ⟨L, hLa, hLM, hLin, hLimg, hmark, hlocj, -⟩ := hε.crossCut_cycle C hC j k
      (by rw [hj]; exact heC) (by rw [hk]; exact hfC) (by rw [hj, hk]; exact hef)
    obtain ⟨Ω₁, Ω₂, M₁, M₂, h⟩ := hΓ.cut_parts_of_crossCut T hε hS hLa hLM hLin (fun z hz => by
        rw [hLimg] at hz
        rcases hz with rfl | rfl
        · obtain ⟨x, hx, y, hy, hxy, hm⟩ := hcutmid hjS
          exact ⟨x, hx, y, hy, hxy, hm⟩
        · obtain ⟨x, hx, y, hy, hxy, hm⟩ := hcutmid hkS
          exact ⟨x, hx, y, hy, hxy, hm⟩) hmark
      ⟨(T.dart j).1, (T.dart j).2, T.adj j, hcutiff hjS, hlocj⟩
    exact ⟨L, Ω₁, Ω₂, M₁, M₂, _, _, hLa, h⟩

end Dinitz1976
