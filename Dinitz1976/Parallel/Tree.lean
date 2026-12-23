module

public import Dinitz1976.Parallel.System
public import Dinitz1976.Plants

/-! # Section 2: the structural tree of a system of parallel cuts

The vertices of the tree are the bundles, and its edges join the bundles that share a cut. -/

@[expose] public section

namespace Dinitz1976

universe u

variable {V : Type u} {𝓛 : Set (Set V)}

/-- The bundles of `𝓛`, the vertices of its structural tree. -/
def Bundle (𝓛 : Set (Set V)) : Type u := {B : Set (Set V) // IsBundle 𝓛 B}

/-- The structural tree `Δ` of `𝓛`: two bundles are joined when they share a cut, on its two sides. -/
def structuralTree (𝓛 : Set (Set V)) : SimpleGraph (Bundle 𝓛) :=
  SimpleGraph.fromRel fun B B' => ∃ X ∈ B.1, Xᶜ ∈ B'.1

/-- The map `ψ`: the bundle to which a vertex is attributed. -/
noncomputable def IsParallelSystem.psi (h : IsParallelSystem 𝓛) (v : V) : Bundle 𝓛 :=
  ⟨(h.existsUnique_attributed v).choose, (h.existsUnique_attributed v).choose_spec.1.1⟩

theorem structuralTree_adj_iff (h : IsParallelSystem 𝓛) {B B' : Bundle 𝓛} :
    (structuralTree 𝓛).Adj B B' ↔ ∃ X ∈ B.1, Xᶜ ∈ B'.1 := by
  rw [structuralTree, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h' | ⟨X, hX, hX'⟩⟩
    · exact h'
    · exact ⟨Xᶜ, hX', by rwa [compl_compl]⟩
  · rintro ⟨X, hX, hX'⟩
    refine ⟨?_, Or.inl ⟨X, hX, hX'⟩⟩
    rintro rfl
    obtain ⟨hX𝓛, h₁⟩ := h.eq_branches_of_mem B.2 hX
    have h₂ := (h.eq_branches_of_mem B.2 hX').2
    rw [compl_compl] at h₂
    exact (h.bundles_of_cut hX𝓛).1 (h₂.symm.trans h₁)

theorem IsParallelSystem.finite_bundle (h : IsParallelSystem 𝓛) : Finite (Bundle 𝓛) := by
  change Finite {B | IsBundle 𝓛 B}
  refine (h.finite.finite_subsets.subset fun B hB => ?_).to_subtype
  obtain ⟨O, hO, rfl⟩ := h.isBundle_iff.1 hB
  exact fun X hX => hO.subset hX.prop

/-- The orientation of a bundle. -/
def Bundle.orientation (B : Bundle 𝓛) : Set (Set V) := {X ∈ 𝓛 | ∃ Y ∈ B.1, X ⊆ Y}

theorem Bundle.orientation_eq (h : IsParallelSystem 𝓛) (B : Bundle 𝓛) {O : Set (Set V)}
    (hO : IsOrientation 𝓛 O) (hB : B.1 = tops O) : B.orientation = O := by
  ext X
  rw [hO.mem_iff h, ← hB]
  rfl

theorem Bundle.isOrientation (h : IsParallelSystem 𝓛) (B : Bundle 𝓛) :
    IsOrientation 𝓛 B.orientation ∧ tops B.orientation = B.1 := by
  obtain ⟨O, hO, hB⟩ := h.isBundle_iff.1 B.2
  rw [B.orientation_eq h hO hB.symm]
  exact ⟨hO, hB⟩

theorem Bundle.ext_orientation (h : IsParallelSystem 𝓛) {B B' : Bundle 𝓛}
    (he : B.orientation = B'.orientation) : B = B' := by
  apply Subtype.ext
  rw [← (B.isOrientation h).2, he, (B'.isOrientation h).2]

/-- The bundle of the cut `(X, Xᶜ)` and its side `X`. -/
def bundleOf {X : Set V} (hX : X ∈ 𝓛) : Bundle 𝓛 := ⟨branches 𝓛 X, Or.inl ⟨X, hX, rfl⟩⟩

theorem orientation_bundleOf (h : IsParallelSystem 𝓛) {X : Set V} (hX : X ∈ 𝓛) :
    (bundleOf hX).orientation = dart 𝓛 X :=
  Bundle.orientation_eq h _ (h.isOrientation_dart hX) (h.tops_dart hX).symm

theorem IsParallelSystem.orientation_psi (h : IsParallelSystem 𝓛) (v : V) :
    (h.psi v).orientation = sidesAvoiding 𝓛 v := by
  have hv : Attributed (h.psi v).1 v := (h.existsUnique_attributed v).choose_spec.1.2
  obtain ⟨hO, hB⟩ := (h.psi v).isOrientation h
  rw [← hB] at hv
  exact (hO.attributed_iff h).1 hv

/-- The bundles on the side `X` of the cut `(X, Xᶜ)`. -/
def bundleSide (𝓛 : Set (Set V)) (X : Set V) : Set (Bundle 𝓛) := {B | Xᶜ ∈ B.orientation}

theorem bundleSide_compl (h : IsParallelSystem 𝓛) {X : Set V} (hX : X ∈ 𝓛) :
    bundleSide 𝓛 Xᶜ = (bundleSide 𝓛 X)ᶜ := by
  ext B
  have := (B.isOrientation h).1.compl_iff X hX
  simp only [bundleSide, compl_compl, Set.mem_ofPred_eq, Set.mem_compl_iff, this, not_not]

/-- A vertex is on the side `X` when its bundle is. -/
theorem IsParallelSystem.preimage_bundleSide (h : IsParallelSystem 𝓛) {X : Set V} (hX : X ∈ 𝓛) :
    h.psi ⁻¹' bundleSide 𝓛 X = X := by
  ext v
  rw [Set.mem_preimage, bundleSide, Set.mem_ofPred_eq, h.orientation_psi]
  simp [sidesAvoiding, h.compl_mem X hX]

theorem eq_compl_of_mem_dart {X Y : Set V} (h₁ : Y ∈ dart 𝓛 X) (h₂ : Y ∉ dart 𝓛 Xᶜ) : Y = Xᶜ := by
  obtain ⟨hY, h₁⟩ := h₁
  simp only [dart, Set.mem_ofPred_eq, hY, true_and, compl_compl, not_or] at h₂
  rcases h₁ with h₁ | h₁
  · by_contra hne
    exact h₂.2 (h₁.ssubset_of_ne hne)
  · exact absurd h₁.subset h₂.1

/-- The one edge of the structural tree between the bundles on the side `X` and the others. -/
theorem cutEdgeSet_bundleSide (h : IsParallelSystem 𝓛) {X : Set V} (hX : X ∈ 𝓛) :
    cutEdgeSet (structuralTree 𝓛) (bundleSide 𝓛 X) =
      {s(bundleOf hX, bundleOf (h.compl_mem X hX))} := by
  have hXc := h.compl_mem X hX
  ext e
  constructor
  · rintro ⟨he, B, hB, B', hB', rfl⟩
    rw [SimpleGraph.mem_edgeSet, structuralTree_adj_iff h] at he
    obtain ⟨Y, hY, hY'⟩ := he
    obtain ⟨hY𝓛, h₁⟩ := h.eq_branches_of_mem B.2 hY
    have h₂ := (h.eq_branches_of_mem B'.2 hY').2
    rw [compl_compl] at h₂
    have hYc := h.compl_mem Y hY𝓛
    have e₁ : B = bundleOf hYc := Subtype.ext h₁
    have e₂ : B' = bundleOf hY𝓛 := Subtype.ext h₂
    have h₃ : Xᶜ ∈ dart 𝓛 Yᶜ := by
      have : Xᶜ ∈ B.orientation := hB
      rwa [e₁, orientation_bundleOf h] at this
    have h₄ : Xᶜ ∉ dart 𝓛 Yᶜᶜ := by
      have : Xᶜ ∉ B'.orientation := hB'
      rwa [e₂, orientation_bundleOf h, ← compl_compl Y] at this
    have h₅ := eq_compl_of_mem_dart h₃ h₄
    rw [compl_compl] at h₅
    subst h₅
    have e₃ : bundleOf hYc = bundleOf hX :=
      Subtype.ext (by change branches 𝓛 Xᶜᶜ = branches 𝓛 X; rw [compl_compl])
    rw [Set.mem_singleton_iff, e₁, e₂, e₃]
  · rintro rfl
    refine ⟨?_, _, ?_, _, ?_, rfl⟩
    · rw [SimpleGraph.mem_edgeSet, structuralTree_adj_iff h]
      exact ⟨Xᶜ, Or.inl rfl, Or.inl rfl⟩
    · change Xᶜ ∈ (bundleOf hX).orientation
      rw [orientation_bundleOf h]
      exact (h.compl_mem_tops_dart hX).prop
    · change ¬ Xᶜ ∈ (bundleOf hXc).orientation
      rw [orientation_bundleOf h, (h.isOrientation_dart hXc).compl_iff X hX, not_not]
      have := (h.compl_mem_tops_dart hXc).prop
      rwa [compl_compl] at this

/-- Every edge of the structural tree joins the two bundles of a cut. -/
theorem exists_eq_of_mem_edgeSet (h : IsParallelSystem 𝓛) {e : Sym2 (Bundle 𝓛)}
    (he : e ∈ (structuralTree 𝓛).edgeSet) :
    ∃ (X : Set V) (hX : X ∈ 𝓛), e = s(bundleOf hX, bundleOf (h.compl_mem X hX)) := by
  induction e using Sym2.ind with
  | h B B' =>
    rw [SimpleGraph.mem_edgeSet, structuralTree_adj_iff h] at he
    obtain ⟨Y, hY, hY'⟩ := he
    obtain ⟨hY𝓛, h₁⟩ := h.eq_branches_of_mem B.2 hY
    have h₂ := (h.eq_branches_of_mem B'.2 hY').2
    rw [compl_compl] at h₂
    refine ⟨Y, hY𝓛, ?_⟩
    rw [Sym2.eq_swap]
    exact congr_arg₂ (fun a b => s(a, b)) (Subtype.ext h₂) (Subtype.ext h₁)

/-- The structural graph of a system of parallel cuts is a tree (`tree`), p. 296. -/
theorem IsParallelSystem.structuralTree_isTree (h : IsParallelSystem 𝓛) :
    (structuralTree 𝓛).IsTree := by
  constructor
  · rw [SimpleGraph.connected_iff]
    refine ⟨?_, ⟨⟨_, (exists_isBundle 𝓛).choose_spec⟩⟩⟩
    -- By induction on the number of cuts that separate the two bundles.
    have key : ∀ (n : ℕ) (B B' : Bundle 𝓛), (B.orientation \ B'.orientation).ncard = n →
        (structuralTree 𝓛).Reachable B B' := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro B B' hn
        obtain ⟨hO, hB⟩ := B.isOrientation h
        obtain ⟨hO', hB'⟩ := B'.isOrientation h
        by_cases hsub : B.orientation ⊆ B'.orientation
        · rw [Bundle.ext_orientation h (hO.eq_of_subset hO' hsub)]
        · obtain ⟨X, hX, hXO'⟩ : ∃ X ∈ tops B.orientation, X ∉ B'.orientation := by
            by_contra hcon
            push Not at hcon
            refine hsub fun Y hY => ?_
            obtain ⟨X, hX, hYX⟩ := hO.exists_tops h hY
            exact hO'.down X (hcon X hX) Y (hO.subset hY) hYX
          have hX𝓛 := hO.subset hX.prop
          have hXc := h.compl_mem X hX𝓛
          have hXO := hO.eq_dart h hX
          have hadj : (structuralTree 𝓛).Adj B (bundleOf hX𝓛) := by
            rw [structuralTree_adj_iff h]
            exact ⟨X, hB ▸ hX, Or.inl rfl⟩
          have hfin : (B.orientation \ B'.orientation).Finite :=
            h.finite.subset (Set.sdiff_subset.trans hO.subset)
          have hlt : ((bundleOf hX𝓛).orientation \ B'.orientation).ncard < n := by
            rw [← hn]
            refine Set.ncard_lt_ncard ⟨fun Y hY => ⟨?_, hY.2⟩, fun hcon => ?_⟩ hfin
            · by_contra hYO
              rw [orientation_bundleOf h] at hY
              rw [hXO] at hYO
              have := eq_compl_of_mem_dart hY.1 hYO
              rw [this] at hY
              exact hY.2 ((hO'.compl_iff X hX𝓛).2 hXO')
            · have := (hcon ⟨hX.prop, hXO'⟩).1
              rw [orientation_bundleOf h] at this
              exact ((h.isOrientation_dart hX𝓛).compl_iff X hX𝓛).1
                (h.compl_mem_tops_dart hX𝓛).prop this
          exact hadj.reachable.trans (ih _ hlt _ _ rfl)
    exact fun B B' => key _ B B' rfl
  · intro B C hC
    obtain ⟨e, he⟩ : ∃ e, e ∈ C.edges := by
      cases C with
      | nil => exact absurd rfl hC.ne_nil
      | cons h p => exact ⟨_, List.mem_cons_self⟩
    obtain ⟨X, hX, rfl⟩ := exists_eq_of_mem_edgeSet h (C.edges_subset_edgeSet he)
    exact not_isCyclicEdge_of_cutEdgeSet_eq_singleton (cutEdgeSet_bundleSide h hX) ⟨_, C, hC, he⟩

theorem not_isCyclicEdge_of_isTree {W : Type u} {Δ : SimpleGraph W} (hΔ : Δ.IsTree) (e : Sym2 W) :
    ¬ IsCyclicEdge Δ e := fun ⟨_, C, hC, _⟩ => hΔ.isAcyclic C hC

/-- **The proper cuts of a tree are its one-edge cuts** (`tree-one-edge`), p. 296. -/
theorem isProperCut_iff_of_isTree {W : Type u} {Δ : SimpleGraph W} (hΔ : Δ.IsTree) (c : ℝ)
    (X : Set W) : (cPlant Δ c).IsProperCut X ↔ ∃ e, cutEdgeSet Δ X = {e} := by
  rw [(isPlant_of_isTree hΔ).isProperCut_iff]
  constructor
  · rintro (⟨e, -, h⟩ | ⟨e, f, u, C, -, hC, -⟩)
    · exact ⟨e, h⟩
    · exact absurd hC (hΔ.isAcyclic C)
  · rintro ⟨e, h⟩
    exact Or.inl ⟨e, not_isCyclicEdge_of_isTree hΔ e, h⟩

/-- The proper cuts of the structural tree, one for each cut of the system. -/
theorem IsParallelSystem.properCuts_structuralTree (h : IsParallelSystem 𝓛) (c : ℝ) :
    (cPlant (structuralTree 𝓛) c).properCuts =
      {R | ∃ X ∈ 𝓛, R = s(bundleSide 𝓛 X, (bundleSide 𝓛 X)ᶜ)} := by
  have hT := h.structuralTree_isTree
  ext R
  constructor
  · rintro ⟨S, hS, rfl⟩
    obtain ⟨e, he⟩ := (isProperCut_iff_of_isTree hT c S).1 hS
    obtain ⟨X, hX, rfl⟩ := exists_eq_of_mem_edgeSet h (he ▸ rfl : e ∈ cutEdgeSet _ S).1
    exact ⟨X, hX, sym2_eq_of_cutEdgeSet_eq hT.connected (he.trans (cutEdgeSet_bundleSide h hX).symm)⟩
  · rintro ⟨X, hX, rfl⟩
    exact ⟨_, (isProperCut_iff_of_isTree hT c _).2 ⟨_, cutEdgeSet_bundleSide h hX⟩, rfl⟩

theorem pullCut_mk {W : Type u} (φ : V → W) (X : Set W) :
    pullCut φ s(X, Xᶜ) = s(φ ⁻¹' X, (φ ⁻¹' X)ᶜ) := rfl

theorem IsParallelSystem.pullCut_bundleSide (h : IsParallelSystem 𝓛) {X : Set V} (hX : X ∈ 𝓛) :
    pullCut h.psi s(bundleSide 𝓛 X, (bundleSide 𝓛 X)ᶜ) = s(X, Xᶜ) := by
  rw [pullCut_mk, h.preimage_bundleSide hX]

/-- Two vertices are attributed to one bundle when no cut of the system separates them. -/
theorem IsParallelSystem.psi_eq_iff (h : IsParallelSystem 𝓛) {v₁ v₂ : V} :
    h.psi v₁ = h.psi v₂ ↔ ∀ X ∈ 𝓛, v₁ ∈ X ↔ v₂ ∈ X := by
  constructor
  · intro he X hX
    have := congr_arg (X ∈ ·.orientation) he
    simp only [h.orientation_psi, sidesAvoiding, Set.mem_ofPred_eq, hX, true_and] at this
    exact not_iff_not.1 (iff_of_eq this)
  · intro hv
    apply Bundle.ext_orientation h
    rw [h.orientation_psi, h.orientation_psi]
    ext X
    simp only [sidesAvoiding, Set.mem_ofPred_eq]
    exact and_congr_right fun hX => not_congr (hv X hX)

theorem IsParallelSystem.bijOn_pullCut_psi (h : IsParallelSystem 𝓛) (c : ℝ) :
    Set.BijOn (pullCut h.psi) (cPlant (structuralTree 𝓛) c).properCuts
      {R | ∃ X ∈ 𝓛, R = s(X, Xᶜ)} := by
  rw [h.properCuts_structuralTree]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨X, hX, rfl⟩
    exact ⟨X, hX, h.pullCut_bundleSide hX⟩
  · rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩ he
    rw [h.pullCut_bundleSide hX, h.pullCut_bundleSide hY] at he
    rcases Sym2.eq_iff.1 he with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · rfl
    · rw [bundleSide_compl h hY, compl_compl, Sym2.eq_swap]
  · rintro _ ⟨X, hX, rfl⟩
    exact ⟨_, ⟨X, hX, rfl⟩, h.pullCut_bundleSide hX⟩

/-- **The map `ψ*`** (`psi-star`), p. 296. The vertices merged by `ψ` are those that no cut separates, `ψ*`
is a one-to-one correspondence between the proper cuts of the structural tree and the cuts of the
system, and it brings the one-edge cut determined by the edge `{x_S', x_S''}` to the cut
`R(S', S'')` that the two bundles share. -/
theorem IsParallelSystem.psi_star (h : IsParallelSystem 𝓛) (c : ℝ) :
    (∀ v₁ v₂, h.psi v₁ = h.psi v₂ ↔ ∀ X ∈ 𝓛, v₁ ∈ X ↔ v₂ ∈ X) ∧
      Set.BijOn (pullCut h.psi) (cPlant (structuralTree 𝓛) c).properCuts
        {R | ∃ X ∈ 𝓛, R = s(X, Xᶜ)} ∧
      ∀ X ∈ 𝓛, ∀ (B B' : Bundle 𝓛) (P : Set (Bundle 𝓛)), B.1 = branches 𝓛 X →
        B'.1 = branches 𝓛 Xᶜ → cutEdgeSet (structuralTree 𝓛) P = {s(B, B')} →
          pullCut h.psi s(P, Pᶜ) = s(X, Xᶜ) := by
  refine ⟨fun _ _ => h.psi_eq_iff, h.bijOn_pullCut_psi c, fun X hX B B' P hB hB' hP => ?_⟩
  rw [← h.pullCut_bundleSide hX]
  congr 1
  refine sym2_eq_of_cutEdgeSet_eq h.structuralTree_isTree.connected (hP.trans ?_)
  rw [cutEdgeSet_bundleSide h hX]
  exact congr_arg _ (congr_arg₂ (fun a b => s(a, b)) (Subtype.ext hB) (Subtype.ext hB'))

/-- **The structure of a finite system of parallel partitions of a set** (`fn2`), footnote 2, p. 293.
There is a finite tree `Δ` and a map `ψ` from the set to its vertices such that two elements have the
same image when no partition of the system separates them, and `ψ*` is a one-to-one correspondence
between the proper cuts of `Δ` and the partitions of the system. -/
theorem IsParallelSystem.exists_tree (h : IsParallelSystem 𝓛) (c : ℝ) :
    ∃ (W : Type u) (_ : Finite W) (Δ : SimpleGraph W) (ψ : V → W), Δ.IsTree ∧
      (∀ v₁ v₂, ψ v₁ = ψ v₂ ↔ ∀ X ∈ 𝓛, v₁ ∈ X ↔ v₂ ∈ X) ∧
      Set.BijOn (pullCut ψ) (cPlant Δ c).properCuts {R | ∃ X ∈ 𝓛, R = s(X, Xᶜ)} :=
  ⟨Bundle 𝓛, h.finite_bundle, structuralTree 𝓛, h.psi, h.structuralTree_isTree, (h.psi_star c).1,
    (h.psi_star c).2.1⟩

/-- Two one-edge cuts of a connected graph are parallel. -/
theorem not_transversal_of_cutEdgeSet_eq_singleton {W : Type u} {Δ : SimpleGraph W}
    (hΔ : Δ.Connected) {X Y : Set W} {e f : Sym2 W} (hX : cutEdgeSet Δ X = {e})
    (hY : cutEdgeSet Δ Y = {f}) : ¬ Transversal X Y := by
  -- Each side of the first cut that the second one parts contains the two ends of its edge.
  have key : ∀ X : Set W, cutEdgeSet Δ X = {e} → (X ∩ Y).Nonempty → (X ∩ Yᶜ).Nonempty →
      ∃ p ∈ X, ∃ q ∈ X, f = s(p, q) := by
    rintro X hX ⟨x, hx, hxY⟩ ⟨y, hy, hyY⟩
    obtain ⟨p, hp, q, hq, hpq⟩ := (reachable_of_cutEdgeSet_eq_singleton hΔ hX hx hy)
      |>.exists_adj_of_mem_of_notMem (X := X ∩ Y) ⟨hx, hxY⟩ (fun h => hyY h.2)
    rw [SimpleGraph.deleteEdges_adj] at hpq
    have hqX : q ∈ X := by
      by_contra hqX
      exact hpq.2 (hX ▸ ⟨hpq.1, p, hp.1, q, hqX, rfl⟩ : s(p, q) ∈ ({e} : Set _))
    have : s(p, q) ∈ cutEdgeSet Δ Y := ⟨hpq.1, p, hp.2, q, fun h => hq ⟨hqX, h⟩, rfl⟩
    rw [hY] at this
    exact ⟨p, hp.1, q, hqX, this.symm⟩
  rintro ⟨h₁, h₂, h₃, h₄⟩
  obtain ⟨p, hp, q, hq, h⟩ := key X hX h₁ h₂
  obtain ⟨p', hp', q', hq', h'⟩ := key Xᶜ ((cutEdgeSet_compl X).trans hX) h₃ h₄
  rcases Sym2.eq_iff.1 (h.symm.trans h') with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact hp' hp
  · exact hq' hp

/-- **The proper cuts of a tree** (`pcuts-tree-cuts`), p. 296: when all the edges have the weight `c`, the
proper cuts, the minimum cuts, the p-cuts and the one-edge cuts are the same. -/
theorem tree_cuts {W : Type u} [Finite W] {Δ : SimpleGraph W} (hΔ : Δ.IsTree) {c : ℝ} (hc : 0 < c) :
    (cPlant Δ c).properCuts = (cPlant Δ c).minCuts ∧ (cPlant Δ c).minCuts = (cPlant Δ c).pCuts ∧
      (∀ X, (cPlant Δ c).IsProperCut X ↔ ∃ e, cutEdgeSet Δ X = {e}) ∧ ∀ e, (cPlant Δ c).weight e = c := by
  have hP := isPlant_of_isTree hΔ
  have hone := isProperCut_iff_of_isTree hΔ c
  refine ⟨(hP.minCuts_eq hc).symm, ?_, hone, fun e => ?_⟩
  · refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨X, hX, rfl⟩
      refine ⟨X, ⟨hX, fun Y hY => ?_⟩, rfl⟩
      obtain ⟨e, he⟩ := (hone X).1 ((hP.isMinCut_iff hc).1 hX)
      obtain ⟨f, hf⟩ := (hone Y).1 ((hP.isMinCut_iff hc).1 hY)
      exact not_transversal_of_cutEdgeSet_eq_singleton hΔ.connected he hf
    · rintro _ ⟨X, hX, rfl⟩
      exact ⟨X, hX.1, rfl⟩
  · simp [cPlant, not_isCyclicEdge_of_isTree hΔ]

end Dinitz1976
