module

public import Dinitz1976.Plants
public import PlaneGraphs.Drawing.Replace

/-! # Section 7: the part of a plant inside a cycle

In a plane drawing of a plant, the part of the plant inside a simple cycle `C` is joined to `C` at
single vertices: each of its components is joined by edges to at most one vertex of `C`, p. 304 of
the original. The combinatorial facts behind it, and those that the regularization of the drawing
(`Dinitz1976/Circumference/Regular.lean`) uses: a plant has no chord of a cycle, a walk from a set of
vertices to a vertex outside it first leaves the set along an edge, and a cycle through a piece of the
graph that is joined to the rest only at one vertex stays in the piece. -/

@[expose] public section

namespace Dinitz1976

universe u

variable {W : Type u} {Γ : SimpleGraph W}

open SimpleGraph

/-! ### Walks through a set of vertices -/

/-- `v` and `u` are joined by a walk all of whose vertices are in `K`. -/
def ReachIn (Γ : SimpleGraph W) (K : Set W) (v u : W) : Prop :=
  ∃ p : Γ.Walk v u, ∀ t ∈ p.support, t ∈ K

namespace ReachIn

variable {K : Set W} {v u w : W}

theorem refl (hv : v ∈ K) : ReachIn Γ K v v :=
  ⟨Walk.nil, fun t ht => by
    rw [Walk.support_nil, List.mem_singleton] at ht
    rwa [ht]⟩

theorem symm (h : ReachIn Γ K v u) : ReachIn Γ K u v := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.reverse, fun t ht => hp t (by rwa [Walk.support_reverse, List.mem_reverse] at ht)⟩

theorem trans (h : ReachIn Γ K v u) (h' : ReachIn Γ K u w) : ReachIn Γ K v w := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := h'
  refine ⟨p.append q, fun t ht => ?_⟩
  rcases (Walk.mem_support_append_iff p q).1 ht with ht | ht
  exacts [hp t ht, hq t ht]

theorem of_adj (hv : v ∈ K) (hu : u ∈ K) (h : Γ.Adj v u) : ReachIn Γ K v u :=
  ⟨h.toWalk, fun t ht => by
    rw [Adj.toWalk, Walk.support_cons, Walk.support_nil] at ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact hv
    · rwa [List.mem_singleton.1 ht]⟩

theorem mem_left (h : ReachIn Γ K v u) : v ∈ K :=
  let ⟨p, hp⟩ := h
  hp v p.start_mem_support

/-- A vertex on a walk through `K` is reached from its start through `K`. -/
theorem of_mem_support [DecidableEq W] {p : Γ.Walk v u} (hp : ∀ t ∈ p.support, t ∈ K)
    {w : W} (hw : w ∈ p.support) : ReachIn Γ K v w :=
  ⟨p.takeUntil w hw, fun t ht => hp t (p.support_takeUntil_subset_support hw ht)⟩

end ReachIn

/-- A walk from a vertex of `K` to a vertex outside `K` leaves `K` along an edge: there is a vertex `u`
reached through `K` and a neighbour of `u` outside `K`. -/
theorem exists_reachIn_adj_notMem {K : Set W} {a b : W} (q : Γ.Walk a b) (ha : a ∈ K)
    (hb : b ∉ K) : ∃ u w, ReachIn Γ K a u ∧ Γ.Adj u w ∧ w ∉ K := by
  induction q with
  | nil => exact absurd ha hb
  | @cons a c b h q ih =>
    by_cases hc : c ∈ K
    · obtain ⟨u, w, hu, huw, hw⟩ := ih hc hb
      exact ⟨u, w, (ReachIn.of_adj ha hc h).trans hu, huw, hw⟩
    · exact ⟨a, c, ReachIn.refl ha, h, hc⟩

/-- A walk from a vertex of `T` other than `x` to a vertex outside `T` passes through `x`, when every
edge from a vertex of `T` other than `x` stays in `T`. -/
theorem mem_support_of_forall_adj {T : Set W} {x : W}
    (hT : ∀ ⦃u w : W⦄, u ∈ T → u ≠ x → Γ.Adj u w → w ∈ T) {a b : W} (q : Γ.Walk a b)
    (ha : a ∈ T) (hb : b ∉ T) : x ∈ q.support := by
  induction q with
  | nil => exact absurd ha hb
  | @cons a c b h q ih =>
    by_cases hax : a = x
    · rw [Walk.support_cons, hax]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (hT ha hax h) hb)

/-- A simple cycle through a vertex of `T` other than `x` lies in `T`, when `x` is in `T` and every edge
from a vertex of `T` other than `x` stays in `T`: a cycle that left `T` would pass through `x` on the way
out and on the way back. -/
theorem support_subset_of_isCycle {T : Set W} {x : W}
    (hT : ∀ ⦃u w : W⦄, u ∈ T → u ≠ x → Γ.Adj u w → w ∈ T) (hxT : x ∈ T) {z : W}
    {c : Γ.Walk z z} (hc : c.IsCycle) {v : W} (hv : v ∈ c.support) (hvT : v ∈ T) (hvx : v ≠ x) :
    ∀ w ∈ c.support, w ∈ T := by
  classical
  intro w hw
  by_contra hwT
  have hw' : w ∈ (c.rotate v hv).support := by
    rwa [← Walk.mem_verts_toSubgraph, Walk.toSubgraph_rotate, Walk.mem_verts_toSubgraph]
  have hxP : x ∈ ((c.rotate v hv).takeUntil w hw').support :=
    mem_support_of_forall_adj hT _ hvT hwT
  have hxQ : x ∈ ((c.rotate v hv).dropUntil w hw').reverse.support :=
    mem_support_of_forall_adj hT _ hvT hwT
  rw [Walk.support_reverse, List.mem_reverse] at hxQ
  have hxw : x ≠ w := fun h => hwT (h ▸ hxT)
  have hnodup := (hc.rotate hv).support_nodup
  rw [← Walk.take_spec _ hw', Walk.tail_support_append] at hnodup
  rw [← Walk.cons_tail_support] at hxP hxQ
  have hxP' := (List.mem_cons.1 hxP).resolve_left hvx.symm
  have hxQ' := (List.mem_cons.1 hxQ).resolve_left hxw
  exact (List.nodup_append.1 hnodup).2.2 x hxP' x hxQ' rfl

/-! ### Cycles of a plant -/

/-- Two vertices of a simple cycle are joined by a path along the cycle. -/
theorem exists_path_of_mem_support {z : W} {C : Γ.Walk z z} (hC : C.IsCycle) {x y : W}
    (hx : x ∈ C.support) (hy : y ∈ C.support) :
    ∃ P : Γ.Walk x y, P.IsPath ∧ (∀ e ∈ P.edges, e ∈ C.edges) ∧ ∀ t ∈ P.support, t ∈ C.support := by
  classical
  have hy' : y ∈ (C.rotate x hx).support := by
    rwa [← Walk.mem_verts_toSubgraph, Walk.toSubgraph_rotate, Walk.mem_verts_toSubgraph]
  refine ⟨(C.rotate x hx).takeUntil y hy', (hC.rotate hx).isPath_takeUntil hy', fun e he =>
    (C.rotate_edges x hx).mem_iff.1 ((C.rotate x hx).edges_takeUntil_subset_edges hy' he), fun t ht => ?_⟩
  have ht' := (C.rotate x hx).support_takeUntil_subset_support hy' ht
  rwa [← Walk.mem_verts_toSubgraph, Walk.toSubgraph_rotate, Walk.mem_verts_toSubgraph] at ht'

/-- A vertex of a simple cycle has two distinct neighbours along the cycle. -/
theorem exists_mem_edges_of_mem_support {z : W} {C : Γ.Walk z z} (hC : C.IsCycle) {x : W}
    (hx : x ∈ C.support) : ∃ a b, a ≠ b ∧ s(x, a) ∈ C.edges ∧ s(x, b) ∈ C.edges := by
  classical
  have hC' := hC.rotate hx
  have hnil := hC'.not_nil
  refine ⟨(C.rotate x hx).snd, (C.rotate x hx).penultimate, hC'.snd_ne_penultimate,
    (C.rotate_edges x hx).mem_iff.1 (Walk.mk_start_snd_mem_edges hnil),
    (C.rotate_edges x hx).mem_iff.1 ?_⟩
  rw [Sym2.eq_swap]
  exact Walk.mk_penultimate_end_mem_edges hnil

/-- In a plant, an edge between two vertices of a simple cycle is an edge of the cycle: otherwise it
would close, with the path along the cycle between its ends, a second simple cycle with these two
vertices in common. -/
theorem IsPlant.mem_edges_of_adj (hΓ : IsPlant Γ) {z : W} {C : Γ.Walk z z} (hC : C.IsCycle)
    {u w : W} (hu : u ∈ C.support) (hw : w ∈ C.support) (h : Γ.Adj u w) : s(u, w) ∈ C.edges := by
  by_contra hne
  obtain ⟨P, hP, hPC, -⟩ := exists_path_of_mem_support hC hw hu
  have hc : (Walk.cons h P).IsCycle := (Walk.cons_isCycle_iff P h).2 ⟨hP, fun h' => hne (hPC _ h')⟩
  have hsub : (Walk.cons h P).toSubgraph ≠ C.toSubgraph := fun heq =>
    hne ((mem_edges_iff_of_toSubgraph_eq heq).1 (by rw [Walk.edges_cons]; exact List.mem_cons_self))
  refine h.ne (hΓ.2 _ C hc hC hsub ⟨?_, ?_⟩ ⟨?_, ?_⟩) <;> rw [Walk.mem_verts_toSubgraph]
  · exact Walk.start_mem_support _
  · exact hu
  · rw [Walk.support_cons]
    exact List.mem_cons_of_mem _ P.start_mem_support
  · exact hw

/-- In a plant, if a walk off a simple cycle `C` joins a neighbour of a vertex `x` of `C` to a
neighbour of a vertex `y` of `C`, then `x = y`. Otherwise the walk, made a path, and the path along `C`
from `y` to `x` would form a second simple cycle that meets `C` in `x` and `y`. -/
theorem IsPlant.eq_of_walk (hΓ : IsPlant Γ) {z : W} {C : Γ.Walk z z} (hC : C.IsCycle)
    {v v' x y : W} (p : Γ.Walk v v') (hp : ∀ t ∈ p.support, t ∉ C.support) (hx : x ∈ C.support)
    (hy : y ∈ C.support) (hvx : Γ.Adj v x) (hvy : Γ.Adj v' y) : x = y := by
  classical
  by_contra hxy
  obtain ⟨Q, hQ, hQC, hQs⟩ := exists_path_of_mem_support hC hy hx
  set P := (p.concat hvy).bypass with hP
  have hPpath : P.IsPath := Walk.bypass_isPath _
  have hPs : ∀ t ∈ P.support, t ∈ p.support ∨ t = y := by
    intro t ht
    have ht' := Walk.support_bypass_subset_support _ ht
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at ht'
    exact ht'
  have hvC : v ∉ C.support := hp v p.start_mem_support
  -- The walk `P` from `v` to `y`, then `Q` from `y` to `x`, is a path.
  have hPQ : (P.append Q).IsPath := by
    rw [Walk.isPath_append]
    refine ⟨hPpath, hQ.tail, ?_⟩
    · intro t htP htQ
      have hyQ : y ∉ Q.support.tail := by
        have := hQ.support_nodup
        rw [← Walk.cons_tail_support] at this
        exact (List.nodup_cons.1 this).1
      rcases hPs t htP with ht | rfl
      · exact hp t ht (hQs t (List.mem_of_mem_tail htQ))
      · exact hyQ htQ
  have hxv : s(x, v) ∉ (P.append Q).edges := by
    intro he
    rcases List.mem_append.1 (Walk.edges_append P Q ▸ he) with he | he
    · rcases hPs x (P.fst_mem_support_of_mem_edges he) with hx' | hx'
      · exact hp x hx' hx
      · exact hxy hx'
    · exact hvC (hQs v (Q.snd_mem_support_of_mem_edges he))
  have hc : (Walk.cons hvx.symm (P.append Q)).IsCycle :=
    (Walk.cons_isCycle_iff _ hvx.symm).2 ⟨hPQ, hxv⟩
  have hsub : (Walk.cons hvx.symm (P.append Q)).toSubgraph ≠ C.toSubgraph := by
    intro heq
    apply hvC
    rw [← Walk.mem_verts_toSubgraph, ← heq, Walk.mem_verts_toSubgraph, Walk.support_cons]
    exact List.mem_cons_of_mem _ (Walk.start_mem_support _)
  refine hxy (hΓ.2 _ C hc hC hsub ⟨?_, ?_⟩ ⟨?_, ?_⟩) <;> rw [Walk.mem_verts_toSubgraph]
  · exact Walk.start_mem_support _
  · exact hx
  · rw [Walk.support_cons, Walk.support_append]
    exact List.mem_cons_of_mem _ (List.mem_append_left _ P.end_mem_support)
  · exact hy

/-- **The part inside a cycle is attached at one vertex** (`regular-attach`), p. 304. In a plane drawing
of a plant, each component of the part of the plant inside a simple cycle `C` is joined by edges to at
most one vertex of `C`: otherwise there would be a cycle meeting `C` in more than one vertex. Two vertices
of one component are joined by a walk through vertices inside `C`. -/
theorem IsPlant.eq_of_adj_of_inside (hΓ : IsPlant Γ) (D : Γ.PlaneDrawing) {z : W}
    {C : Γ.Walk z z} (hC : C.IsCycle) {v v' x y : W} (p : Γ.Walk v v')
    (hp : ∀ t ∈ p.support, D.pos t ∈ D.inside C) (hx : x ∈ C.support) (hy : y ∈ C.support)
    (hvx : Γ.Adj v x) (hvy : Γ.Adj v' y) : x = y :=
  hΓ.eq_of_walk hC p (fun t ht => D.notMem_support_of_pos_mem_inside hC (hp t ht)) hx hy hvx hvy

end Dinitz1976
