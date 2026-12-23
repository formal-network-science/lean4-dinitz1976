module

public import Dinitz1976.Plants
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Prod.Lex.Basic

/-! # A closed walk around a plant

A plant has a closed walk that visits all of its vertices and passes each edge that is on no cycle twice or
never, and each simple cycle once or never. It crosses every proper cut at most twice, so that in the
order of the first visits one of the sides of the cut is an interval. The paper announces the theorem on
circumference disposition and the bound on the number of minimum cuts and does not prove them in
the available text; this walk proves both. -/

@[expose] public section

namespace Dinitz1976

universe u

variable {W : Type u} {Γ : SimpleGraph W}

open Classical in
/-- The closed walk `p` passes each edge that is on no simple cycle twice or never, and each simple cycle
once or never. -/
structure IsTraversal {w : W} (p : Γ.Walk w w) : Prop where
  bridge : ∀ e, ¬ IsCyclicEdge Γ e → p.edges.count e = 0 ∨ p.edges.count e = 2
  cycle : ∀ (u : W) (C : Γ.Walk u u), C.IsCycle →
    (∀ e ∈ C.edges, p.edges.count e = 0) ∨ ∀ e ∈ C.edges, p.edges.count e = 1

/-- A closed walk inserted in another at a common vertex. -/
theorem exists_insert {w x : W} (p : Γ.Walk w w) (hx : x ∈ p.support) (q : Γ.Walk x x) :
    ∃ p' : Γ.Walk w w, (∀ v ∈ p.support, v ∈ p'.support) ∧ (∀ v ∈ q.support, v ∈ p'.support) ∧
      p'.edges.Perm (p.edges ++ q.edges) := by
  classical
  refine ⟨(p.takeUntil x hx).append (q.append (p.dropUntil x hx)), fun v hv => ?_, fun v hv => ?_, ?_⟩
  · rw [← p.take_spec hx, SimpleGraph.Walk.mem_support_append_iff] at hv
    simp only [SimpleGraph.Walk.mem_support_append_iff]
    tauto
  · simp only [SimpleGraph.Walk.mem_support_append_iff]
    tauto
  · have : p.edges = (p.takeUntil x hx).edges ++ (p.dropUntil x hx).edges := by
      rw [← SimpleGraph.Walk.edges_append, p.take_spec hx]
    rw [SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_append, this, List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm

/-- A traversal that does not visit every vertex can be extended. -/
theorem IsTraversal.exists_extension (hΓ : IsPlant Γ) {w y : W} {p : Γ.Walk w w}
    (hp : IsTraversal p) (hy : y ∉ p.support) :
    ∃ (y' : W) (p' : Γ.Walk w w), IsTraversal p' ∧ y' ∉ p.support ∧ y' ∈ p'.support ∧
      ∀ v ∈ p.support, v ∈ p'.support := by
  classical
  obtain ⟨x, hx, z, hz, hxz⟩ := (SimpleGraph.connected_iff_forall_exists_adj.1 hΓ.1).2
    {v | v ∈ p.support} ⟨w, p.start_mem_support⟩ ⟨y, hy⟩
  have hcount : p.edges.count s(x, z) = 0 :=
    List.count_eq_zero.2 fun h => hz (p.snd_mem_support_of_mem_edges h)
  by_cases hc : IsCyclicEdge Γ s(x, z)
  · -- Insert the simple cycle of the edge.
    obtain ⟨u, C, hC, he⟩ := hc
    have hxC := C.fst_mem_support_of_mem_edges he
    set q := C.rotate x hxC with hq
    have hqC : q.IsCycle := hC.rotate hxC
    have hqe : s(x, z) ∈ q.edges := (C.rotate_edges x hxC).mem_iff.2 he
    obtain ⟨p', h₁, h₂, h₃⟩ := exists_insert p hx q
    refine ⟨z, p', ⟨fun e hec => ?_, fun u' D hD => ?_⟩, hz,
      h₂ z (q.snd_mem_support_of_mem_edges hqe), h₁⟩
    · have : q.edges.count e = 0 := List.count_eq_zero.2 fun h => hec ⟨_, q, hqC, h⟩
      rw [h₃.count_eq, List.count_append, this, add_zero]
      exact hp.bridge e hec
    · by_cases hshare : ∃ e ∈ D.edges, e ∈ q.edges
      · obtain ⟨e, heD, heq⟩ := hshare
        have hsame := hΓ.edgeInOneCycle D q hD hqC e heD heq
        have hmem : ∀ f, f ∈ D.edges ↔ f ∈ q.edges := fun f => mem_edges_iff_of_toSubgraph_eq hsame
        right
        intro f hf
        have hf₁ : q.edges.count f = 1 :=
          List.count_eq_one_of_mem hqC.isTrail.edges_nodup ((hmem f).1 hf)
        have hf₀ : p.edges.count f = 0 := by
          rcases hp.cycle u' D hD with h | h
          · exact h f hf
          · have := h s(x, z) ((hmem _).2 hqe)
            omega
        rw [h₃.count_eq, List.count_append, hf₀, hf₁]
      · push Not at hshare
        have key : ∀ f ∈ D.edges, p'.edges.count f = p.edges.count f := fun f hf => by
          rw [h₃.count_eq, List.count_append, List.count_eq_zero.2 (hshare f hf), add_zero]
        exact (hp.cycle u' D hD).imp (fun h f hf => (key f hf).trans (h f hf))
          (fun h f hf => (key f hf).trans (h f hf))
  · -- Pass the edge in both directions.
    let q : Γ.Walk x x := .cons hxz (.cons hxz.symm .nil)
    have hqe : q.edges = [s(x, z), s(x, z)] := by simp [q, Sym2.eq_swap]
    obtain ⟨p', h₁, h₂, h₃⟩ := exists_insert p hx q
    refine ⟨z, p', ⟨fun e hec => ?_, fun u' D hD => ?_⟩, hz, h₂ z (by simp [q]), h₁⟩
    · rw [h₃.count_eq, List.count_append, hqe]
      by_cases hexz : e = s(x, z)
      · subst hexz
        simp [hcount]
      · rw [List.count_eq_zero.2 (by simp [hexz] : e ∉ [s(x, z), s(x, z)]), add_zero]
        exact hp.bridge e hec
    · have key : ∀ f ∈ D.edges, p'.edges.count f = p.edges.count f := fun f hf => by
        have hne : f ≠ s(x, z) := fun he => hc ⟨_, D, hD, he ▸ hf⟩
        rw [h₃.count_eq, List.count_append, hqe,
          List.count_eq_zero.2 (by simp [hne] : f ∉ [s(x, z), s(x, z)]), add_zero]
      exact (hp.cycle u' D hD).imp (fun h f hf => (key f hf).trans (h f hf))
        (fun h f hf => (key f hf).trans (h f hf))

/-- **A plant has a closed walk that visits all its vertices, passes each edge on no simple cycle at most
twice, and each simple cycle at most once.** -/
theorem exists_isTraversal [Finite W] (hΓ : IsPlant Γ) (w : W) :
    ∃ p : Γ.Walk w w, IsTraversal p ∧ ∀ v, v ∈ p.support := by
  classical
  have key : ∀ (n : ℕ) (p : Γ.Walk w w), IsTraversal p → {v | v ∉ p.support}.ncard = n →
      ∃ p : Γ.Walk w w, IsTraversal p ∧ ∀ v, v ∈ p.support := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro p hp hn
      by_cases hall : ∀ v, v ∈ p.support
      · exact ⟨p, hp, hall⟩
      · push Not at hall
        obtain ⟨y, hy⟩ := hall
        obtain ⟨y', p', hp', hy₁, hy₂, hsub⟩ := hp.exists_extension hΓ hy
        refine ih _ ?_ p' hp' rfl
        rw [← hn]
        exact Set.ncard_lt_ncard ⟨fun v hv hvp => hv (hsub v hvp), fun h => h hy₁ hy₂⟩ (Set.toFinite _)
  refine key _ .nil ⟨fun e _ => Or.inl (by simp), fun u C _ => Or.inl fun e _ => by simp⟩ rfl

open Classical in
/-- A traversal crosses a proper cut at most twice. -/
theorem IsTraversal.countP_crosses_le (hΓ : IsPlant Γ) {w : W} {p : Γ.Walk w w} (hp : IsTraversal p)
    {c : ℝ} {S : Set W} (hS : (cPlant Γ c).IsProperCut S) :
    p.edges.countP (fun e => Sym2.Crosses S e) ≤ 2 := by
  have hcross : ∀ e ∈ p.edges, (Sym2.Crosses S e ↔ e ∈ cutEdgeSet Γ S) := fun e he =>
    ⟨fun h => ⟨p.edges_subset_edgeSet he, h⟩, fun h => h.2⟩
  rcases (hΓ.isProperCut_iff c S).1 hS with ⟨e, he, h⟩ | ⟨e, f, u, C, hef, hC, he, hf, h⟩
  · have : p.edges.countP (fun e => Sym2.Crosses S e) = p.edges.count e := by
      rw [List.count]
      refine List.countP_congr fun g hg => ?_
      rw [decide_eq_true_eq, hcross g hg, h, Set.mem_singleton_iff, beq_iff_eq]
    rw [this]
    rcases hp.bridge e he with h | h <;> omega
  · have : p.edges.countP (fun e => Sym2.Crosses S e) ≤ p.edges.count e + p.edges.count f := by
      rw [List.count, List.count]
      have hor : p.edges.countP (fun e => Sym2.Crosses S e) =
          p.edges.countP (fun g => (g == e) || (g == f)) := by
        refine List.countP_congr fun g hg => ?_
        rw [decide_eq_true_eq, hcross g hg, h]
        simp
      rw [hor]
      induction p.edges with
      | nil => simp
      | cons a l ih =>
        simp only [List.countP_cons]
        by_cases h₁ : a = e <;> by_cases h₂ : a = f <;> simp [h₁, h₂] <;> omega
    refine this.trans ?_
    rcases hp.cycle u C hC with h | h
    · rw [h e he, h f hf]
      omega
    · rw [h e he, h f hf]

open Classical in
/-- **A side that a closed walk enters once is an interval of times.** The walk starts outside `S` and
crosses it at most twice: when it is in `S` at the times `i` and `k`, it is in `S` between them. -/
theorem getVert_mem_of_between {w : W} (p : Γ.Walk w w) {S : Set W} (hw : w ∉ S)
    (hS : p.edges.countP (fun e => Sym2.Crosses S e) ≤ 2) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k)
    (hi : p.getVert i ∈ S) (hk : p.getVert k ∈ S) : p.getVert j ∈ S := by
  by_contra hj
  -- A walk between the two sides crosses `S`.
  have odd : ∀ {a b : W} (q : Γ.Walk a b), ¬ (a ∈ S ↔ b ∈ S) →
      1 ≤ q.edges.countP (fun e => Sym2.Crosses S e) := by
    intro a b q hab
    by_contra hlt
    have h0 : q.edges.countP (fun e => Sym2.Crosses S e) = 0 := by omega
    exact hab ((q.even_countP_crosses_iff S).1 (h0 ▸ Even.zero))
  have cut : ∀ {a b : W} (q : Γ.Walk a b) (n : ℕ),
      q.edges.countP (fun e => Sym2.Crosses S e) =
        (q.take n).edges.countP (fun e => Sym2.Crosses S e) +
          (q.drop n).edges.countP (fun e => Sym2.Crosses S e) := by
    intro a b q n
    conv_lhs => rw [← q.append_take_drop_eq n]
    rw [SimpleGraph.Walk.edges_append, List.countP_append]
  have e₁ : (p.drop i).getVert (j - i) = p.getVert j := by
    rw [SimpleGraph.Walk.drop_getVert, Nat.add_sub_cancel' hij]
  have e₂ : ((p.drop i).drop (j - i)).getVert (k - j) = p.getVert k := by
    rw [SimpleGraph.Walk.drop_getVert, SimpleGraph.Walk.drop_getVert]
    congr 1
    omega
  have h₁ := odd (p.take i) (by tauto)
  have h₂ := odd ((p.drop i).take (j - i)) (by rw [e₁]; tauto)
  have h₃ := odd (((p.drop i).drop (j - i)).take (k - j)) (by rw [e₂, e₁]; tauto)
  have h₄ := odd (((p.drop i).drop (j - i)).drop (k - j)) (by rw [e₂]; tauto)
  have c₁ := cut p i
  have c₂ := cut (p.drop i) (j - i)
  have c₃ := cut ((p.drop i).drop (j - i)) (k - j)
  omega

/-- **The order of the first visits.** The vertices of a plant can be numbered so that one of the sides of
each proper cut consists of the vertices whose numbers are in an interval. -/
theorem exists_visit_order [Finite W] (hΓ : IsPlant Γ) :
    ∃ t : W → ℕ, Function.Injective t ∧ ∀ (c : ℝ) (S : Set W), (cPlant Γ c).IsProperCut S →
      ∃ a b, S = {w | a ≤ t w ∧ t w ≤ b} ∨ Sᶜ = {w | a ≤ t w ∧ t w ≤ b} := by
  classical
  obtain ⟨w₀⟩ := hΓ.1.nonempty
  obtain ⟨p, hp, hall⟩ := exists_isTraversal hΓ w₀
  have hex : ∀ w, ∃ i, p.getVert i = w := fun w => by
    obtain ⟨i, hi, -⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.1 (hall w)
    exact ⟨i, hi⟩
  have ht : ∀ w, p.getVert (Nat.find (hex w)) = w := fun w => Nat.find_spec (hex w)
  refine ⟨fun w => Nat.find (hex w), fun w w' h => ?_, fun c S hS => ?_⟩
  · rw [← ht w, ← ht w']
    exact congr_arg p.getVert h
  -- The side that does not contain the start of the walk.
  have key : ∀ S : Set W, (cPlant Γ c).IsProperCut S → w₀ ∉ S →
      ∃ a b, S = {w | a ≤ Nat.find (hex w) ∧ Nat.find (hex w) ≤ b} := by
    intro S hS hw
    obtain ⟨⟨x, hx⟩, -⟩ := hS.nonempty ((cPlant_connected c).2 hΓ.1)
    have hfin : {w | w ∈ S}.Finite := Set.toFinite _
    obtain ⟨a, ha, hamin⟩ := Set.exists_min_image S (fun w => Nat.find (hex w)) (Set.toFinite _) ⟨x, hx⟩
    obtain ⟨b, hb, hbmax⟩ := Set.exists_max_image S (fun w => Nat.find (hex w)) (Set.toFinite _) ⟨x, hx⟩
    refine ⟨Nat.find (hex a), Nat.find (hex b), Set.ext fun w => ⟨fun h => ⟨hamin w h, hbmax w h⟩, ?_⟩⟩
    rintro ⟨h₁, h₂⟩
    rw [← ht w]
    exact getVert_mem_of_between p hw (hp.countP_crosses_le hΓ hS) h₁ h₂
      (by rwa [ht a]) (by rwa [ht b])
  by_cases hw : w₀ ∈ S
  · obtain ⟨a, b, h⟩ := key Sᶜ (WeightedGraph.isProperCut_compl_iff.2 hS) (fun h => h hw)
    exact ⟨a, b, Or.inr h⟩
  · obtain ⟨a, b, h⟩ := key S hS hw
    exact ⟨a, b, Or.inl h⟩

/-- A set of consecutive numbers, neither empty nor full, is an arc `(i, j]` or the complement of one. -/
theorem exists_Ioc_of_convex {n : ℕ} {I : Set (Fin n)} (hI : I.Nonempty) (hIc : Iᶜ.Nonempty)
    (hconv : ∀ u v w, u ≤ v → v ≤ w → u ∈ I → w ∈ I → v ∈ I) :
    ∃ i j, i < j ∧ (I = Set.Ioc i j ∨ I = (Set.Ioc i j)ᶜ) := by
  obtain ⟨m, hm, hmin⟩ := Set.exists_min_image I id (Set.toFinite _) hI
  obtain ⟨M, hM, hmax⟩ := Set.exists_max_image I id (Set.toFinite _) hI
  have hmem : ∀ u, u ∈ I ↔ m ≤ u ∧ u ≤ M := fun u =>
    ⟨fun hu => ⟨hmin u hu, hmax u hu⟩, fun hu => hconv m u M hu.1 hu.2 hm hM⟩
  have hmM : m ≤ M := hmin M hM
  by_cases h0 : m.val = 0
  · obtain ⟨z, hz⟩ := hIc
    rw [Set.mem_compl_iff, hmem] at hz
    have hzn := z.isLt
    refine ⟨M, ⟨n - 1, by omega⟩, ?_, Or.inr ?_⟩
    · rw [Fin.lt_def]
      rw [Fin.le_def, Fin.le_def] at hz
      change M.val < n - 1
      omega
    · ext u
      rw [hmem, Set.mem_compl_iff, Set.mem_Ioc, Fin.le_def, Fin.le_def, Fin.lt_def, Fin.le_def]
      have := u.isLt
      change m.val ≤ u.val ∧ u.val ≤ M.val ↔ ¬ (M.val < u.val ∧ u.val ≤ n - 1)
      omega
  · refine ⟨⟨m.val - 1, by omega⟩, M, ?_, Or.inl ?_⟩
    · rw [Fin.lt_def]
      rw [Fin.le_def] at hmM
      change m.val - 1 < M.val
      omega
    · ext u
      rw [hmem, Set.mem_Ioc, Fin.le_def, Fin.lt_def]
      change m.val ≤ u.val ∧ u ≤ M ↔ m.val - 1 < u.val ∧ u ≤ M
      refine and_congr_left fun _ => ?_
      omega

/-- **The cyclic order that a map to a plant gives.** The elements of `V` can be numbered so that the sides
of the cuts that `φ*` makes of the proper cuts are the arcs `(i, j]` and their complements. -/
theorem exists_arc_order {V : Type*} [Finite V] [Finite W] (hΓ : IsPlant Γ) (φ : V → W) :
    ∃ r : V ≃ Fin (Nat.card V), ∀ (c : ℝ) (S : Set W), (cPlant Γ c).IsProperCut S →
      (φ ⁻¹' S).Nonempty → (φ ⁻¹' S)ᶜ.Nonempty →
        ∃ i j, i < j ∧ (φ ⁻¹' S = r ⁻¹' Set.Ioc i j ∨ φ ⁻¹' S = (r ⁻¹' Set.Ioc i j)ᶜ) := by
  classical
  obtain ⟨t, -, ht⟩ := exists_visit_order hΓ
  let e : V ≃ Fin (Nat.card V) := Finite.equivFin V
  -- The order of the first visits, ties broken by `e`.
  let key : V → ℕ ×ₗ Fin (Nat.card V) := fun v => toLex (t (φ v), e v)
  have hkey : Function.Injective key := fun u v h => e.injective (congr_arg Prod.snd (toLex.injective h))
  let _ : LinearOrder V := LinearOrder.lift' key hkey
  let _ : Fintype V := Fintype.ofFinite V
  let r : V ≃o Fin (Nat.card V) := (Fintype.orderIsoFinOfCardEq V Nat.card_eq_fintype_card.symm).symm
  have hmono : ∀ {u v : V}, r u ≤ r v → t (φ u) ≤ t (φ v) := by
    intro u v huv
    have h : key u ≤ key v := r.le_iff_le.1 huv
    rcases Prod.Lex.toLex_le_toLex.1 h with h | h
    · exact h.le
    · exact h.1.le
  refine ⟨r.toEquiv, fun c S hS hne hnec => ?_⟩
  have himage : ∀ T : Set V, r.toEquiv ⁻¹' (r.toEquiv '' T) = T := fun T =>
    Set.preimage_image_eq T r.toEquiv.injective
  -- The preimage of an interval of times is a set of consecutive numbers.
  have harc : ∀ T : Set V, T.Nonempty → Tᶜ.Nonempty →
      (∃ a b, T = {v | a ≤ t (φ v) ∧ t (φ v) ≤ b}) →
        ∃ i j, i < j ∧ (T = r.toEquiv ⁻¹' Set.Ioc i j ∨ T = (r.toEquiv ⁻¹' Set.Ioc i j)ᶜ) := by
    rintro T hT hTc ⟨a, b, rfl⟩
    obtain ⟨i, j, hij, h⟩ := exists_Ioc_of_convex (hT.image r.toEquiv)
      (by rw [← Set.image_compl_eq r.toEquiv.bijective]; exact hTc.image _) (by
        rintro _ v _ huv hvw ⟨u, hu, rfl⟩ ⟨w, hw, rfl⟩
        obtain ⟨v, rfl⟩ := r.toEquiv.surjective v
        exact ⟨v, ⟨hu.1.trans (hmono huv), (hmono hvw).trans hw.2⟩, rfl⟩)
    refine ⟨i, j, hij, ?_⟩
    rw [← himage {v | a ≤ t (φ v) ∧ t (φ v) ≤ b}, ← Set.preimage_compl]
    exact h.imp (fun h => by rw [h]) (fun h => by rw [h])
  obtain ⟨a, b, h | h⟩ := ht c S hS
  · exact harc _ hne hnec ⟨a, b, by rw [h]; rfl⟩
  · obtain ⟨i, j, hij, h'⟩ := harc (φ ⁻¹' S)ᶜ hnec (by rwa [compl_compl])
      ⟨a, b, by rw [← Set.preimage_compl, h]; rfl⟩
    refine ⟨i, j, hij, ?_⟩
    rw [compl_eq_comm, eq_comm, or_comm, compl_inj_iff] at h'
    exact h'

end Dinitz1976
