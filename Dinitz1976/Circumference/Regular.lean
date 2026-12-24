module

public import Dinitz1976.Circumference.Attach
public import Dinitz1976.Circumference.Planar
public import PlaneGraphs.Cactus.Induce
public import PlaneGraphs.Cactus.WedgeSector
public import PlaneGraphs.Topology.SectorComplement

/-! # Section 7: a plant has a regular plane representation

Pp. 304-305 of the original. A plane representation of a graph is regular if no vertex and no edge of
the graph lies inside a cycle (`SimpleGraph.PlaneDrawing.IsRegular`), and the plant `Γ` always has one.
The proof is an induction on the number `k > 0` of cycles with vertices or edges inside (`badCycles`).
Take such a cycle `C` and the components of the part of `Γ` inside `C`. Each is joined by edges to one
vertex `x` of `C` (`IsPlant.eq_of_adj_of_inside`). Outside `C` there is a small region at `x`, off the
drawing, whose closure meets the drawing only at `x`; the component, with its edges to `x`, is moved
into it. The new drawing has fewer bad cycles.

The original moves each component keeping its drawing, "deforming it accordingly". This has no meaning
for straight-line drawings, so the step here draws the piece again, by the construction of regular
drawings in a wedge of the package `PlaneGraphs`: the components attached at `x`, with `x` and their
edges to `x`, form a cactus, which that construction draws regularly inside a thin wedge at `x`
(`SimpleGraph.IsCactus.exists_isRegular_image_subset_openWedge`). The wedge lies in the gap at `x` that
follows, counterclockwise, the edge of `C` at `x` on the outside of `C` (`IsPlant.exists_gap`). This gap
is outside `C`, off the drawing near `x`, and inside no cycle without points of the drawing inside, as
such a cycle would contain that edge of `C`, hence be `C`. After the move `C` has nothing inside, the
cycles of the moved components have nothing inside, and every other cycle has inside at most what it had
(`IsPlant.exists_badCycles_subset`). The original says that the number of bad cycles drops by one; here it
drops by at least one, since the bad cycles of the moved components, drawn again regularly, become good
too.

The construction in a wedge by itself gives every finite plant a regular drawing
(`SimpleGraph.IsCactus.exists_isRegular`), and the drawing from which the induction starts, the one of
the cited theorem in its case for plants (`IsPlant.nonempty_planeDrawing`), is already regular. The
induction is proved for every plane drawing (`IsPlant.exists_isRegular_of_planeDrawing`), as the original
argues it. -/

@[expose] public noncomputable section

open Set Metric Complex SimpleGraph SimpleGraph.PlaneDrawing

namespace Dinitz1976

universe u

variable {W : Type u} {Γ : SimpleGraph W}

/-- The bad cycles of a drawing: the simple cycles with a point of the drawing, that is, a vertex or a
point of an edge, inside, each given by its subgraph. -/
def badCycles (D : Γ.PlaneDrawing) : Set Γ.Subgraph :=
  {H | ∃ (z : W) (c : Γ.Walk z z), c.IsCycle ∧ c.toSubgraph = H ∧ ¬ Disjoint D.image (D.inside c)}

/-- Two cycles with the same subgraph have the same inside. -/
theorem inside_eq_of_toSubgraph_eq (D : Γ.PlaneDrawing) {u v : W} {c : Γ.Walk u u}
    {c' : Γ.Walk v v} (h : c.toSubgraph = c'.toSubgraph) : D.inside c = D.inside c' := by
  rw [PlaneDrawing.inside, PlaneDrawing.inside,
    D.polygon_congr fun _ => mem_edges_iff_of_toSubgraph_eq h]

/-- A drawing is regular exactly when it has no bad cycle. -/
theorem isRegular_iff_badCycles_eq_empty (D : Γ.PlaneDrawing) :
    D.IsRegular ↔ badCycles D = ∅ := by
  refine ⟨fun h => Set.eq_empty_of_forall_notMem fun H ⟨z, c, hc, _, hbad⟩ => hbad (h c hc),
    fun h z c hc => ?_⟩
  by_contra hbad
  exact Set.eq_empty_iff_forall_notMem.1 h _ ⟨z, c, hc, rfl, hbad⟩

section Step

variable (D : Γ.PlaneDrawing) {z₀ : W} {C : Γ.Walk z₀ z₀}

/-- In a drawing of a plant, the vertices inside a simple cycle `C` are attached at vertices of `C`:
there is a map `att` that brings each of them to a vertex of `C`, such that an edge from a vertex `u`
inside `C` goes to a vertex inside `C` attached at the same vertex, or to `att u`, and such that each
vertex with the vertices attached at it induces a connected subgraph. A vertex inside `C` is attached
at the vertex of `C` that an edge joins to its component (`IsPlant.eq_of_adj_of_inside`). -/
theorem IsPlant.exists_attach (hΓ : IsPlant Γ) (hC : C.IsCycle) :
    ∃ att : W → W, (∀ v, D.pos v ∈ D.inside C → att v ∈ C.support) ∧
      (∀ ⦃u w : W⦄, D.pos u ∈ D.inside C → Γ.Adj u w →
        (D.pos w ∈ D.inside C ∧ att w = att u) ∨ w = att u) ∧
      ∀ x, (Γ.induce (attachedPiece {v | D.pos v ∈ D.inside C} att x)).Connected := by
  classical
  set K : Set W := {v | D.pos v ∈ D.inside C} with hK
  have hz₀ : z₀ ∉ K := fun h => D.notMem_support_of_pos_mem_inside hC h C.start_mem_support
  have hex : ∀ v ∈ K, ∃ x, x ∈ C.support ∧ ∃ u, ReachIn Γ K v u ∧ Γ.Adj u x := by
    intro v hv
    obtain ⟨q⟩ := hΓ.1.preconnected v z₀
    obtain ⟨u, w, hu, huw, hw⟩ := exists_reachIn_adj_notMem q hv hz₀
    refine ⟨w, ?_, u, hu, huw⟩
    obtain ⟨p, hp⟩ := hu
    exact (D.pos_mem_inside_or_mem_support hC huw (hp u p.end_mem_support)).resolve_left hw
  have huniq : ∀ ⦃v v' x y : W⦄, ReachIn Γ K v v' → (∃ u, ReachIn Γ K v u ∧ Γ.Adj u x) →
      (∃ u', ReachIn Γ K v' u' ∧ Γ.Adj u' y) → x ∈ C.support → y ∈ C.support → x = y := by
    rintro v v' x y hvv' ⟨u, hu, hux⟩ ⟨u', hu', huy⟩ hx hy
    obtain ⟨p, hp⟩ := (hu.symm.trans hvv').trans hu'
    exact hΓ.eq_of_adj_of_inside D hC p hp hx hy hux huy
  choose! att hattC hatt using hex
  have hadj : ∀ ⦃u w : W⦄, u ∈ K → Γ.Adj u w → (w ∈ K ∧ att w = att u) ∨ w = att u := by
    intro u w hu h
    rcases D.pos_mem_inside_or_mem_support hC h hu with hw | hw
    · exact Or.inl ⟨hw, huniq (ReachIn.of_adj hw hu h.symm) (hatt w hw) (hatt u hu)
        (hattC w hw) (hattC u hu)⟩
    · exact Or.inr (huniq (ReachIn.refl hu) ⟨u, ReachIn.refl hu, h⟩ (hatt u hu) hw (hattC u hu))
  refine ⟨att, hattC, hadj, fun x => ?_⟩
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨x, mem_attachedPiece_self K att x⟩, ?_⟩
  rintro ⟨w, hw⟩
  rcases hw with rfl | ⟨hwK, rfl⟩
  · rfl
  · obtain ⟨u, ⟨p, hp⟩, hux⟩ := hatt w hwK
    have hsupp : ∀ t ∈ (p.concat hux).support, t ∈ attachedPiece K att (att w) := by
      intro t ht
      rw [Walk.support_concat, List.mem_append, List.mem_singleton] at ht
      rcases ht with ht | rfl
      · refine Or.inr ⟨hp t ht, huniq (ReachIn.of_mem_support hp ht).symm (hatt t (hp t ht))
          (hatt w hwK) (hattC t (hp t ht)) (hattC w hwK)⟩
      · exact mem_attachedPiece_self _ _ _
    exact ((p.concat hux).induce _ hsupp).reachable.symm

variable [Finite W]

/-- At a vertex `x` of a simple cycle `C` with a point of the drawing inside, in a drawing of a plant,
let `a` be the neighbour of `x` on `C` whose edge is followed counterclockwise by the outside of `C`.
The gap of `x` after the edge to `a` has a positive angle, and for every small radius it lies outside
`C`, meets no point of the drawing, and meets the inside of no cycle without points of the drawing
inside. Such a cycle would have the edge from `x` to `a` on the frontier of its inside, hence as one
of its edges, and would be `C`. -/
theorem IsPlant.exists_gap (hΓ : IsPlant Γ) (hC : C.IsCycle)
    (hbad : ¬ Disjoint D.image (D.inside C)) {x : W} (hx : x ∈ C.support) :
    ∃ a, Γ.Adj x a ∧ 0 < ccwAngle (D.dir x a) (D.dir x (D.nextCCW x a)) ∧ ∃ ρ > 0, ∀ r, 0 < r →
      r ≤ ρ → D.gap x a r ⊆ D.outside C ∧ Disjoint (D.gap x a r) D.image ∧
        ∀ ⦃z : W⦄ (c : Γ.Walk z z), c.IsCycle → Disjoint D.image (D.inside c) →
          Disjoint (D.gap x a r) (D.inside c) := by
  obtain ⟨a₀, b₀, hab₀, ha₀, hb₀⟩ := exists_mem_edges_of_mem_support hC hx
  obtain ⟨r₁, hr₁, hsec⟩ := D.exists_diskSector_subset_inside hC ha₀ hb₀ hab₀
  obtain ⟨a, b, hab, ha, hb, hout⟩ : ∃ a b, a ≠ b ∧ s(x, a) ∈ C.edges ∧ s(x, b) ∈ C.edges ∧
      diskSector (D.pos x) r₁ (D.dir x a) (D.dir x b) ⊆ D.outside C := by
    rcases hsec with ⟨-, h⟩ | ⟨h, -⟩
    · exact ⟨b₀, a₀, hab₀.symm, hb₀, ha₀, h⟩
    · exact ⟨a₀, b₀, hab₀, ha₀, hb₀, h⟩
  have hxa : Γ.Adj x a := C.adj_of_mem_edges ha
  have hxb : Γ.Adj x b := C.adj_of_mem_edges hb
  have hna : D.nextCCW x a ≠ a := D.nextCCW_ne_self hxb hab.symm
  have hpos : 0 < ccwAngle (D.dir x a) (D.dir x (D.nextCCW x a)) :=
    D.ccwAngle_dir_pos hxa (D.adj_nextCCW hxa) hna.symm
  have hle : ccwAngle (D.dir x a) (D.dir x (D.nextCCW x a)) ≤ ccwAngle (D.dir x a) (D.dir x b) :=
    D.ccwAngle_nextCCW_le hxb hab.symm
  obtain ⟨r₂, hr₂, hgap⟩ := D.exists_disjoint_gap_image x
  refine ⟨a, hxa, hpos, min r₁ r₂, lt_min hr₁ hr₂, fun r hr hrρ => ?_⟩
  have hgapD : Disjoint (D.gap x a r) D.image :=
    (hgap a hxa).mono_left (diskSector_mono (hrρ.trans (min_le_right _ _)))
  refine ⟨?_, hgapD, fun z c hc hgood => ?_⟩
  · rintro z ⟨hzd, hzp, h1, h2⟩
    refine hout ⟨hzd.trans_le (hrρ.trans (min_le_left _ _)), hzp, h1, Or.inl ?_⟩
    rcases h2 with h2 | h2
    · exact h2.trans_le hle
    · exact absurd h2 hpos.ne'
  have hdisj : Disjoint (D.gap x a r) (D.polygon c) := hgapD.mono_right (D.polygon_subset_image c)
  rcases D.subset_inside_or_subset_outside (D.isConnected_gap hxa hr) hdisj with hin | hout'
  swap
  · exact (D.disjoint_inside_outside c).symm.mono_left hout'
  exfalso
  -- A point `q` of the edge from `x` to `a`, near `x`, is in the closure of the gap, hence in the
  -- closure of the inside of `c`; being a point of the drawing, it is on the polygon of `c`.
  have hd : D.dir x a ≠ 0 := D.dir_ne_zero hxa.ne
  have hdn : 0 < ‖D.dir x a‖ := norm_pos_iff.2 hd
  set s : ℝ := min (1 / 2) (r / (2 * ‖D.dir x a‖)) with hs
  have hs0 : 0 < s := lt_min (by norm_num) (div_pos hr (by positivity))
  have hs1 : s < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hsr : ‖(s : ℂ) * D.dir x a‖ < r := by
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hs0]
    calc s * ‖D.dir x a‖ ≤ r / (2 * ‖D.dir x a‖) * ‖D.dir x a‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hdn.le
      _ = r / 2 := by field_simp
      _ < r := half_lt_self hr
  set q := D.pos x + s * D.dir x a with hq
  have hqcl : q ∈ closure (D.gap x a r) := add_mul_mem_closure_diskSector hd hs0 hsr
  have hqseg : q ∈ D.seg s(x, a) := by
    rw [seg_mk, segment_eq_image']
    exact ⟨s, ⟨hs0.le, hs1.le⟩, by simp only [hq, PlaneDrawing.dir, Complex.real_smul]⟩
  have hqx : q ≠ D.pos x := by
    intro h
    have : (s : ℂ) * D.dir x a = 0 := by linear_combination h
    exact mul_ne_zero (ofReal_ne_zero.2 hs0.ne') hd this
  have hqa : q ≠ D.pos a := by
    intro h
    rw [hq, PlaneDrawing.dir] at h
    have : ((1 - s : ℝ) : ℂ) * (D.pos a - D.pos x) = 0 := by
      push_cast
      linear_combination -h
    exact mul_ne_zero (ofReal_ne_zero.2 (by linarith)) (sub_ne_zero.2 (D.injective.ne hxa.ne).symm)
      this
  have hqin : q ∈ D.inside c ∪ D.polygon c := by
    have h := closure_mono hin hqcl
    rwa [closure_eq_self_union_frontier, D.frontier_inside hc] at h
  have hqpoly : q ∈ D.polygon c :=
    hqin.resolve_left fun h => hgood.ne_of_mem (D.seg_subset_image hxa hqseg) h rfl
  have hec : s(x, a) ∈ c.edges := D.mem_edges_of_mem_seg_of_mem_polygon hxa hqseg hqpoly hqx hqa
  have hsub := hΓ.edgeInOneCycle c C hc hC _ hec ha
  exact hbad (by rw [← inside_eq_of_toSubgraph_eq D hsub]; exact hgood)

/-- **The step of the induction of (Reg)**, pp. 304-305. In a drawing of a finite plant with a bad cycle
`C`, moving the components of the part inside `C` gives a drawing whose bad cycles are bad cycles of the
first drawing other than `C`. Each vertex `x` of `C` with the vertices attached at it is drawn again,
regularly, in a wedge inside the gap of `IsPlant.exists_gap` at `x` (`PlaneDrawing.exists_replace`). A
cycle through a moved vertex stays among the vertices attached at one vertex `x` and `x`, and its inside
is in the wedge, where the only points of the new drawing are those of the regular drawing of the piece.
Any other cycle keeps its polygon: `C` has nothing inside any more, and a cycle without points inside
gets none, since the gaps meet no inside of such a cycle. -/
theorem IsPlant.exists_badCycles_subset (hΓ : IsPlant Γ) (hC : C.IsCycle)
    (hbad : ¬ Disjoint D.image (D.inside C)) :
    ∃ D' : Γ.PlaneDrawing, badCycles D' ⊆ badCycles D \ {C.toSubgraph} := by
  classical
  set K : Set W := {v | D.pos v ∈ D.inside C} with hK
  obtain ⟨att, hattC, hadj, hconn⟩ := hΓ.exists_attach D hC
  have hattK : ∀ u ∈ K, att u ∉ K :=
    fun u hu h => D.notMem_support_of_pos_mem_inside hC h (hattC u hu)
  have hgap' : ∀ x, ∃ a, ∃ ρ > 0, x ∈ C.support → Γ.Adj x a ∧
      0 < ccwAngle (D.dir x a) (D.dir x (D.nextCCW x a)) ∧ ∀ r, 0 < r → r ≤ ρ →
        D.gap x a r ⊆ D.outside C ∧ Disjoint (D.gap x a r) D.image ∧
          ∀ ⦃z : W⦄ (c : Γ.Walk z z), c.IsCycle → Disjoint D.image (D.inside c) →
            Disjoint (D.gap x a r) (D.inside c) := by
    intro x
    by_cases hx : x ∈ C.support
    · obtain ⟨a, hxa, hpos, ρ, hρ, h⟩ := hΓ.exists_gap D hC hbad hx
      exact ⟨a, ρ, hρ, fun _ => ⟨hxa, hpos, h⟩⟩
    · exact ⟨x, 1, one_pos, fun h => absurd h hx⟩
  choose a ρ hρ hgap using hgap'
  -- One radius for all the gaps, less than half the distance between two vertices.
  obtain ⟨r, hr, hrρ, hrd⟩ : ∃ r > 0, (∀ x, r ≤ ρ x) ∧
      ∀ x y, x ≠ y → r + r ≤ dist (D.pos x) (D.pos y) := by
    have : Nonempty W := ⟨z₀⟩
    let f : W × W → ℝ := fun p => if p.fst = p.snd then ρ p.fst else
      min (ρ p.fst) (dist (D.pos p.fst) (D.pos p.snd) / 2)
    have hf : ∀ p, 0 < f p := by
      intro p
      simp only [f]
      split_ifs with h
      · exact hρ _
      · exact lt_min (hρ _) (half_pos (dist_pos.2 (D.injective.ne h)))
    obtain ⟨p₀, hp₀⟩ := Finite.exists_min f
    refine ⟨f p₀, hf p₀, fun x => (hp₀ (x, x)).trans_eq (ite_eq_left rfl), fun x y hxy => ?_⟩
    have h : f p₀ ≤ dist (D.pos x) (D.pos y) / 2 :=
      (hp₀ (x, y)).trans (by simp only [f, ite_eq_right hxy]; exact min_le_right _ _)
    linarith
  set Ω : W → Set ℂ := fun x => D.gap x (a x) r with hΩdef
  have hΩD : ∀ x ∈ C.support, Disjoint (Ω x) D.image :=
    fun x hx => ((hgap x hx).2.2 r hr (hrρ x)).2.1
  have hΩout : ∀ x ∈ C.support, Ω x ⊆ D.outside C :=
    fun x hx => ((hgap x hx).2.2 r hr (hrρ x)).1
  have hΩgood : ∀ x ∈ C.support, ∀ ⦃z : W⦄ (c : Γ.Walk z z), c.IsCycle →
      Disjoint D.image (D.inside c) → Disjoint (Ω x) (D.inside c) :=
    fun x hx => ((hgap x hx).2.2 r hr (hrρ x)).2.2
  have hΩΩ : ∀ x y, x ≠ y → Disjoint (Ω x) (Ω y) := fun x y hxy =>
    (ball_disjoint_ball (hrd x y hxy)).mono diskSector_subset_ball diskSector_subset_ball
  have hinsΩ : ∀ x ∈ C.support, ∀ y ∈ C.support, x ≠ y →
      Disjoint (insert (D.pos x) (Ω x)) (insert (D.pos y) (Ω y)) := by
    intro x hx y hy hxy
    refine Set.disjoint_left.2 fun z hzx hzy => ?_
    rcases hzx with rfl | hzx <;> rcases hzy with hzy | hzy
    · exact hxy (D.injective hzy)
    · exact (hΩD y hy).ne_of_mem hzy (D.pos_mem_image x) rfl
    · exact (hΩD x hx).ne_of_mem hzx (hzy ▸ D.pos_mem_image y) rfl
    · exact (hΩΩ x y hxy).ne_of_mem hzx hzy rfl
  -- The drawing of each piece, in a wedge inside its gap.
  have hE' : ∀ x, ∃ E : (Γ.induce (attachedPiece K att x)).PlaneDrawing, E.IsRegular ∧
      (x ∈ C.support → E.pos ⟨x, mem_attachedPiece_self K att x⟩ = D.pos x ∧
        E.image ⊆ insert (D.pos x) (Ω x)) := by
    intro x
    have hcac : (Γ.induce (attachedPiece K att x)).IsCactus :=
      (isPlant_iff_isCactus.1 hΓ).induce (hconn x)
    by_cases hx : x ∈ C.support
    · obtain ⟨hxa, hpos, -⟩ := hgap x hx
      obtain ⟨d, hd, θ, hθ, hθπ, hw⟩ :=
        exists_openWedge_subset_diskSector (p := D.pos x) (r := r) (D.dir_ne_zero hxa.ne) hpos
      obtain ⟨E, hEreg, hEx, hEim⟩ := hcac.exists_isRegular_image_subset_openWedge
        ⟨x, mem_attachedPiece_self K att x⟩ (D.pos x) d hd hθ hθπ hr
      exact ⟨E, hEreg, fun _ => ⟨hEx, hEim.trans (insert_subset_insert (hw r le_rfl))⟩⟩
    · obtain ⟨E, hEreg⟩ := hcac.exists_isRegular
      exact ⟨E, hEreg, fun h => absurd h hx⟩
  choose E hEreg hE using hE'
  have hEsub : ∀ u ∈ K, (E (att u)).image ⊆ insert (D.pos (att u)) (Ω (att u)) :=
    fun u hu => (hE _ (hattC u hu)).2
  obtain ⟨D', hD'R, hD'P, hD'img⟩ := D.exists_replace (S := K) (att := att) hattK hadj (Ω := Ω)
    (fun u hu => hΩD _ (hattC u hu)) (fun u _ w _ h => hΩΩ _ _ h) E
    (fun u hu => (hE _ (hattC u hu)).1) hEsub
  have hD'img' : ∀ y ∈ D'.image, y ∈ D.image ∨
      ∃ u ∈ K, y ∈ insert (D.pos (att u)) (Ω (att u)) ∧ y ∈ (E (att u)).image := by
    intro y hy
    rcases hD'img y hy with ⟨w, -, rfl⟩ | ⟨w, w', -, -, h, hyseg⟩ | ⟨u, hu, hyE⟩
    · exact Or.inl (D.pos_mem_image w)
    · exact Or.inl (D.seg_subset_image h hyseg)
    · exact Or.inr ⟨u, hu, hEsub u hu hyE, hyE⟩
  refine ⟨D', ?_⟩
  rintro _ ⟨z, c, hc, rfl, hbad'⟩
  by_cases hcK : ∃ v ∈ c.support, v ∈ K
  · -- A cycle through a moved vertex: its inside is in the wedge of one piece, which is regular.
    exfalso
    obtain ⟨v, hvc, hvK⟩ := hcK
    have hT : ∀ ⦃u w : W⦄, u ∈ attachedPiece K att (att v) → u ≠ att v → Γ.Adj u w →
        w ∈ attachedPiece K att (att v) := by
      intro u w hu hux h
      rcases hu with hu | ⟨huK, hux'⟩
      · exact absurd hu hux
      · rcases hadj huK h with ⟨hwK, hw⟩ | hw
        · exact Or.inr ⟨hwK, hw.trans hux'⟩
        · exact Or.inl (hw.trans hux')
    have hsupp : ∀ w ∈ c.support, w ∈ attachedPiece K att (att v) :=
      support_subset_of_isCycle hT (mem_attachedPiece_self K att (att v)) hc hvc
        (mem_attachedPiece_att hvK)
        (fun h => hattK v hvK (by rwa [← h]))
    have hc' : (c.induce _ hsupp).IsCycle := by
      refine Walk.IsCycle.of_map
        (f := (Embedding.induce (G := Γ) (attachedPiece K att (att v))).toHom) ?_
      rw [Walk.map_induce]
      exact hc
    have hins : (E (att v)).inside (c.induce _ hsupp) = D'.inside c :=
      D'.inside_induce (E (att v)) (fun w hw => (hD'P v hvK w hw).symm) c hsupp
    have hinsub : D'.inside c ⊆ insert (D.pos (att v)) (Ω (att v)) := by
      rw [← hins]
      exact inside_subset_insert_diskSector hr
        (((E (att v)).polygon_subset_image _).trans (hEsub v hvK))
    obtain ⟨y, hyimg, hyin⟩ := Set.not_disjoint_iff.1 hbad'
    have hyE : y ∈ (E (att v)).image := by
      rcases hD'img' y hyimg with hyD | ⟨u, hu, hyu, hyEu⟩
      · rcases hinsub hyin with rfl | hyΩ
        · rw [← (hE _ (hattC v hvK)).1]
          exact (E _).pos_mem_image _
        · exact absurd hyD ((hΩD _ (hattC v hvK)).ne_of_mem hyΩ · rfl)
      · by_cases hux : att u = att v
        · exact hux ▸ hyEu
        · exact absurd (hinsub hyin)
            ((hinsΩ _ (hattC u hu) _ (hattC v hvK) hux).ne_of_mem hyu · rfl)
    exact (hEreg (att v) _ hc').ne_of_mem hyE (hins ▸ hyin) rfl
  · -- A cycle through no moved vertex keeps its polygon.
    push Not at hcK
    have hins : D'.inside c = D.inside c :=
      D'.inside_eq_of_forall_pos_eq D c fun w hw => hD'R w (hcK w hw)
    rw [hins] at hbad'
    refine ⟨⟨z, c, hc, rfl, fun hgood => hbad' ?_⟩, fun hCeq => hbad' ?_⟩
    · refine Set.disjoint_left.2 fun y hy hyin => ?_
      rcases hD'img' y hy with hyD | ⟨u, hu, hyu, -⟩
      · exact hgood.ne_of_mem hyD hyin rfl
      · rcases hyu with rfl | hyΩ
        · exact hgood.ne_of_mem (D.pos_mem_image _) hyin rfl
        · exact (hΩgood _ (hattC u hu) c hc hgood).ne_of_mem hyΩ hyin rfl
    · rw [Set.mem_singleton_iff] at hCeq
      rw [inside_eq_of_toSubgraph_eq D hCeq]
      refine Set.disjoint_left.2 fun y hy hyin => ?_
      rcases hD'img y hy with ⟨w, hw, rfl⟩ | ⟨w, w', hw, hw', h, hyseg⟩ | ⟨u, hu, hyE⟩
      · exact hw hyin
      · exact (D.disjoint_seg_inside hC h hw hw'
          (fun h1 h2 => hΓ.mem_edges_of_adj hC h1 h2 h)).ne_of_mem hyseg hyin rfl
      · rcases hEsub u hu hyE with rfl | hyΩ
        · exact D.notMem_support_of_pos_mem_inside hC hyin (hattC u hu)
        · exact (D.disjoint_inside_outside C).ne_of_mem hyin (hΩout _ (hattC u hu) hyΩ) rfl

end Step

/-- Every drawing of a finite plant can be made regular: by induction on the number of bad cycles, with
the step `IsPlant.exists_badCycles_subset`. -/
theorem IsPlant.exists_isRegular_of_planeDrawing [Finite W] (hΓ : IsPlant Γ)
    (D : Γ.PlaneDrawing) : ∃ D' : Γ.PlaneDrawing, D'.IsRegular := by
  induction hn : (badCycles D).ncard using Nat.strong_induction_on generalizing D with
  | _ n ih =>
    by_cases hD : badCycles D = ∅
    · exact ⟨D, (isRegular_iff_badCycles_eq_empty D).2 hD⟩
    obtain ⟨H, hH⟩ := Set.ne_empty_iff_nonempty.1 hD
    obtain ⟨z, C, hC, rfl, hbad⟩ := hH
    obtain ⟨D', hD'⟩ := hΓ.exists_badCycles_subset D hC hbad
    have hss : badCycles D' ⊂ badCycles D :=
      Set.ssubset_iff_subset_ne.2 ⟨hD'.trans sdiff_subset,
        fun h => (hD' (h ▸ ⟨z, C, hC, rfl, hbad⟩ : C.toSubgraph ∈ badCycles D')).2 rfl⟩
    exact ih _ (hn ▸ Set.ncard_lt_ncard hss) D' rfl

/-- **A plant has a regular plane representation** (`regular`), pp. 304-305. A plane representation is
regular if no vertex and no edge of the graph lies inside a cycle; the plant `Γ` always has a regular
representation. The proof starts from a plane drawing (`IsPlant.nonempty_planeDrawing`) and makes it
regular by the original's induction on the number of bad cycles
(`IsPlant.exists_isRegular_of_planeDrawing`), whose step moves the components of the part inside a bad
cycle, each attached at one vertex of the cycle (`IsPlant.eq_of_adj_of_inside`), out of the cycle. The
original keeps the drawing of each moved component, "deforming it accordingly", which has no meaning for
straight-line drawings: the step draws the piece again by the construction of regular drawings in a wedge
of the package `PlaneGraphs`. That construction by itself gives every finite plant a regular drawing
(`SimpleGraph.IsCactus.exists_isRegular`), and the drawing from which the induction starts, that of the
cited theorem in its case for plants, is already regular; the induction is proved for every plane
drawing, as the original argues. -/
theorem IsPlant.exists_isRegular [Finite W] (hΓ : IsPlant Γ) : ∃ D : Γ.PlaneDrawing, D.IsRegular :=
  let ⟨D⟩ := hΓ.nonempty_planeDrawing
  hΓ.exists_isRegular_of_planeDrawing D

end Dinitz1976
