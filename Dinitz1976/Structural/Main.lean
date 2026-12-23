module

public import Dinitz1976.Structural.Plant

/-! # The main result

The structural graph of Section 5 is the plant of the main result. -/

@[expose] public section

namespace Dinitz1976

universe u v

variable {V : Type u} {E : Type v} [Finite V] [Finite E] {G : WeightedGraph V E}

omit [Finite V] [Finite E] in
theorem unshrink_image_eq {B : Set (Set V)} (hB : B.Pairwise Disjoint)
    (hcov : ∀ x : ShrunkVertex B, x.1 ∈ B) {k : ℕ} (x : Fin (k + 3) ≃ ShrunkVertex B)
    (Q : Set (Fin (k + 3))) : unshrink B (x '' Q) = {v | ∃ l ∈ Q, v ∈ (x l).1} := by
  ext v
  constructor
  · rintro ⟨l, hl, he⟩
    refine ⟨l, hl, ?_⟩
    rw [he]
    exact Or.inl rfl
  · rintro ⟨l, hl, hv⟩
    exact ⟨l, hl, Subtype.ext (shrink_eq_of_mem hB (hcov (x l)) hv).symm⟩

/-- The cyclic order of the sides of a labeled bundle, by the theorem on cycle: consecutive sides are those
that edges join, every vertex is in one of the sides, each arc of sides gives a minimum cut, and each
internal t-cut is given by an arc. -/
theorem exists_cyclic_order (hG : G.Connected) (hw : G.Positive) {B : Set (Set V)}
    (hB : B ∈ labeledBundles G) :
    ∃ (k : ℕ) (x : Fin (k + 3) → Set V), Function.Injective x ∧ Set.range x = B ∧
      (∀ i j, i ≠ j → ((G.edgesBetween (x i) (x j)).Nonempty ↔
        (SimpleGraph.cycleGraph (k + 3)).Adj i j)) ∧
      (∀ v, ∃ i, v ∈ x i) ∧
      (∀ i j, i < j → G.IsMinCut {v | ∃ l, i < l ∧ l ≤ j ∧ v ∈ x l}) ∧
      ∀ Z, G.IsInternal B Z → ∃ i j, i < j ∧ (Z = {v | ∃ l, i < l ∧ l ≤ j ∧ v ∈ x l} ∨
        Z = {v | ∃ l, i < l ∧ l ≤ j ∧ v ∈ x l}ᶜ) := by
  obtain ⟨hB, Z, hZ⟩ := hB
  have h := isParallelSystem_pSystem G
  have hdisj := h.pairwise_disjoint hB
  have hne := hZ.nonempty hw
  have hpos : 0 < G.minWeight := by
    rw [← hZ.1.1.cutWeight_eq]
    exact hG.cutWeight_pos hw hZ.1.1.1 hZ.1.1.2.1
  obtain ⟨hcyc, hcov⟩ := cycle_theorem hG hw hB hZ
  obtain ⟨k, x, hs⟩ := hcyc.exists_sameWeights
  have hset : ∀ i j : Fin (k + 3), {v | ∃ l, i < l ∧ l ≤ j ∧ v ∈ (x l).1} = unshrink B (x '' arc i j) := by
    intro i j
    rw [unshrink_image_eq hdisj hcov]
    ext v
    exact exists_congr fun l => and_assoc.symm
  refine ⟨k, fun i => (x i).1, fun i j hij => x.injective (Subtype.ext hij), ?_, fun i j hij => ?_,
    fun v => ?_, fun i j hij => ?_, fun Z hZ => ?_⟩
  · ext Y
    constructor
    · rintro ⟨i, rfl⟩
      exact hcov (x i)
    · intro hY
      obtain ⟨v, hv⟩ := h.nonempty Y (h.eq_branches_of_mem hB hY).1
      refine ⟨x.symm ⟨Y, v, shrink_eq_of_mem hdisj hY hv⟩, ?_⟩
      change (x (x.symm _)).1 = Y
      rw [Equiv.apply_symm_apply]
  · rw [← WeightedGraph.between_pos_iff hw]
    have hb : G.between (x i).1 (x j).1 =
        (cPlant (SimpleGraph.cycleGraph (k + 3)) G.minWeight).between {i} {j} := by
      rw [← hs i j hij, shrunkGraph_between, unshrink_singleton hdisj _ (hcov _),
        unshrink_singleton hdisj _ (hcov _)]
    rw [hb]
    by_cases hadj : (SimpleGraph.cycleGraph (k + 3)).Adj i j
    · rw [(between_cPlant_cycleGraph _).1 hadj]
      exact iff_of_true (half_pos hpos) hadj
    · rw [(between_cPlant_cycleGraph _).2 hadj]
      exact iff_of_false (lt_irrefl _) hadj
  · refine ⟨x.symm (Set.rangeFactorization (shrink B) v), ?_⟩
    change v ∈ (x (x.symm _)).1
    rw [Equiv.apply_symm_apply]
    exact Or.inl rfl
  · rw [hset, ← shrunkGraph_isMinCut_iff hB hne, hs.isMinCut_iff]
    exact (isMinCut_cycleGraph_iff hpos).2 ⟨i, j, hij, Or.inl rfl⟩
  · obtain ⟨P, rfl, -⟩ := (shrunkGraph_isTCut_iff hB hne).2 Z hZ
    obtain ⟨Q, rfl⟩ := x.surjective.image_surjective P
    have hQ := (shrunkGraph_isMinCut_iff hB hne).2 hZ.1.1
    rw [hs.isMinCut_iff, isMinCut_cycleGraph_iff hpos] at hQ
    obtain ⟨i, j, hij, hQ⟩ := hQ
    refine ⟨i, j, hij, ?_⟩
    rw [hset, ← unshrink_compl, ← Set.image_compl_eq x.bijective]
    exact hQ.imp (fun h => by rw [h]) (fun h => by rw [h])

/-- The labeling of the bundles with an internal t-cut. -/
theorem exists_labeling (hG : G.Connected) (hw : G.Positive) :
    ∃ D : Labeling (pSystem G) (labeledBundles G) fun Y Y' => (G.edgesBetween Y Y').Nonempty,
      (∀ L v, ∃ i, v ∈ D.x L i) ∧ (∀ L i j, i < j → G.IsMinCut (D.arcUnion L i j)) ∧
      ∀ (L : labeledBundles G) Z, G.IsInternal L.1 Z →
        ∃ i j, i < j ∧ (Z = D.arcUnion L i j ∨ Z = (D.arcUnion L i j)ᶜ) := by
  choose k x hinj hrange hadj hcov hmin hint using
    fun L : labeledBundles G => exists_cyclic_order hG hw L.2
  exact ⟨⟨isParallelSystem_pSystem G, fun L => L.2.1, k, x, hinj, hrange, hadj⟩, hcov, hmin, hint⟩

/-- **The structural graph is a `ĉ`-plant** (`gamma`), p. 6: it is a plant, and its cyclic edges are
those between the vertices inserted for one labeled bundle. -/
theorem structuralGraphOf_isPlant (hG : G.Connected) (hw : G.Positive) :
    IsPlant (structuralGraphOf G) ∧
      ∀ p q, (structuralGraphOf G).Adj p q →
        (IsCyclicEdge (structuralGraphOf G) s(p, q) ↔ p.bundle = q.bundle) := by
  obtain ⟨D, -⟩ := exists_labeling hG hw
  exact ⟨D.isPlant, fun p q h => D.isCyclicEdge_iff h⟩

omit [Finite V] [Finite E] in
/-- A cut given by an arc of the inserted cycle of `L` parts no side of `L`. -/
theorem saturated_of_arcUnion_eq
    {D : Labeling (pSystem G) (labeledBundles G) fun Y Y' => (G.edgesBetween Y Y').Nonempty}
    {L : labeledBundles G} {i j : Fin (D.k L + 3)} {X : Set V}
    (he : s(D.arcUnion L i j, (D.arcUnion L i j)ᶜ) = s(X, Xᶜ)) : Saturated L.1 X := by
  have hs := D.saturated_arcUnion L i j
  rcases Sym2.eq_iff.1 he with ⟨rfl, -⟩ | ⟨-, rfl⟩
  · exact hs
  · exact hs.compl

/-- **The structural graph represents the minimum cuts** (`structural-main`), pp. 2 and 6. With the map
`φ` that brings a vertex of `G` to the bundle to which it is attributed, the structural graph `Γ'` of
Section 5 has the properties (a) and (b) of the main result. The correspondence `φ*` is almost
one-to-one: a t-cut is the image of one proper cut of `Γ'`, and a p-cut that of at most three. -/
theorem structuralGraphOf_represents (hG : G.Connected) (hw : G.Positive) :
    ∃ φ : V → StructuralVertex (pSystem G) (labeledBundles G),
      (∀ v, ∃ B, φ v = .inl B ∧ Attributed B.1 v) ∧
      (∀ v₁ v₂, φ v₁ = φ v₂ ↔ ∀ X, G.IsMinCut X → (v₁ ∈ X ↔ v₂ ∈ X)) ∧
      pullCut φ '' (cPlant (structuralGraphOf G) G.minWeight).properCuts = G.minCuts ∧
      (∀ X, G.IsTCut X →
        {R ∈ (cPlant (structuralGraphOf G) G.minWeight).properCuts |
          pullCut φ R = s(X, Xᶜ)}.ncard = 1) ∧
      (∀ X, G.IsPCut X →
        {R ∈ (cPlant (structuralGraphOf G) G.minWeight).properCuts |
          pullCut φ R = s(X, Xᶜ)}.ncard ≤ 3) := by
  have h := isParallelSystem_pSystem G
  obtain ⟨D, hcov, hmin, hint⟩ := exists_labeling hG hw
  have harc : ∀ (L : labeledBundles G) i j, pullCut (D.phi hcov)
      s(D.arcSide L i j, (D.arcSide L i j)ᶜ) = s(D.arcUnion L i j, (D.arcUnion L i j)ᶜ) :=
    fun L i j => by rw [pullCut_mk, D.preimage_arcSide]
  have hside : ∀ X, G.IsPCut X → pullCut (D.phi hcov)
      s(structuralSide (labeledBundles G) (pSystem G) X,
        (structuralSide (labeledBundles G) (pSystem G) X)ᶜ) = s(X, Xᶜ) :=
    fun X hX => by rw [pullCut_mk, D.preimage_side hcov hX]
  have hproper := D.properCuts_eq G.minWeight
  refine ⟨D.phi hcov, fun v => ⟨_, rfl, (h.existsUnique_attributed v).choose_spec.1.2⟩,
    fun v₁ v₂ => (D.phi_eq_iff hcov).trans (forall_isPCut_iff hw v₁ v₂), ?_, fun X hX => ?_,
    fun X hX => ?_⟩
  · -- Property (b).
    rw [structuralGraphOf, D.image_pullCut_phi hcov]
    ext R
    constructor
    · rintro (⟨X, hX, rfl⟩ | ⟨L, i, j, hij, rfl⟩)
      · exact ⟨X, hX.1, rfl⟩
      · exact ⟨_, hmin L i j hij, rfl⟩
    · rintro ⟨X, hX, rfl⟩
      rcases hX.isPCut_or_isTCut with hX | hX
      · exact Or.inl ⟨X, hX, rfl⟩
      · obtain ⟨B, ⟨hB, hXB⟩, -⟩ := existsUnique_isInternal G hX
        obtain ⟨L, rfl⟩ : ∃ L : labeledBundles G, L.1 = B := ⟨⟨B, hB, X, hXB⟩, rfl⟩
        obtain ⟨i, j, hij, rfl | rfl⟩ := hint L X hXB
        · exact Or.inr ⟨L, i, j, hij, rfl⟩
        · exact Or.inr ⟨L, i, j, hij, by rw [compl_compl, Sym2.eq_swap]⟩
  · -- A t-cut comes from one arc of the cycle of the bundle for which it is internal.
    obtain ⟨B, ⟨hB, hXB⟩, hBuniq⟩ := existsUnique_isInternal G hX
    obtain ⟨L₀, rfl⟩ : ∃ L : labeledBundles G, L.1 = B := ⟨⟨B, hB, X, hXB⟩, rfl⟩
    obtain ⟨i, j, hij, hXij⟩ := hint L₀ X hXB
    have hXij' : s(D.arcUnion L₀ i j, (D.arcUnion L₀ i j)ᶜ) = s(X, Xᶜ) := by
      rcases hXij with he | he
      · rw [← he]
      · rw [he, compl_compl, Sym2.eq_swap]
    rw [Set.ncard_eq_one]
    refine ⟨s(D.arcSide L₀ i j, (D.arcSide L₀ i j)ᶜ), ?_⟩
    ext R
    constructor
    · rintro ⟨hR, hRX⟩
      rw [structuralGraphOf, hproper] at hR
      rcases hR with ⟨Y, hY, rfl⟩ | ⟨L, i', j', hij', rfl⟩
      · exfalso
        rw [hside Y hY] at hRX
        rcases Sym2.eq_iff.1 hRX with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact hX.not_mem_pSystem hY
        · exact hX.not_mem_pSystem (h.compl_mem_iff.1 hY)
      · rw [harc] at hRX
        have hL : L = L₀ := Subtype.ext (hBuniq L.1 ⟨L.2.1,
          (isInternal_iff_saturated L.2.1).2 ⟨hX, saturated_of_arcUnion_eq hRX⟩⟩)
        subst hL
        obtain ⟨rfl, rfl⟩ := Labeling.arcUnion_injective _ hij' hij (hRX.trans hXij'.symm)
        rfl
    · rintro rfl
      refine ⟨?_, by rw [harc, hXij']⟩
      rw [structuralGraphOf, hproper]
      exact Or.inr ⟨L₀, i, j, hij, rfl⟩
  · -- A p-cut comes from its edge, and from one arc of the cycle of each of its two bundles.
    let T : Set (Set V) → Set (Sym2 (Set (StructuralVertex (pSystem G) (labeledBundles G)))) :=
      fun B => {R | ∃ L : labeledBundles G, L.1 = B ∧ ∃ i j, i < j ∧
        R = s(D.arcSide L i j, (D.arcSide L i j)ᶜ) ∧ pullCut (D.phi hcov) R = s(X, Xᶜ)}
    have hT : ∀ B, (T B).ncard ≤ 1 := by
      intro B
      rw [Set.ncard_le_one_iff_subsingleton]
      rintro _ ⟨L, hL, i, j, hij, rfl, hRX⟩ _ ⟨L', hL', i', j', hij', rfl, hRX'⟩
      obtain rfl : L = L' := Subtype.ext (hL.trans hL'.symm)
      rw [harc] at hRX hRX'
      obtain ⟨rfl, rfl⟩ := Labeling.arcUnion_injective _ hij hij' (hRX.trans hRX'.symm)
      rfl
    have hsub : {R ∈ (cPlant (structuralGraphOf G) G.minWeight).properCuts |
        pullCut (D.phi hcov) R = s(X, Xᶜ)} ⊆
        {s(structuralSide (labeledBundles G) (pSystem G) X,
          (structuralSide (labeledBundles G) (pSystem G) X)ᶜ)} ∪
          (T (branches (pSystem G) X) ∪ T (branches (pSystem G) Xᶜ)) := by
      rintro R ⟨hR, hRX⟩
      rw [structuralGraphOf, hproper] at hR
      rcases hR with ⟨Y, hY, rfl⟩ | ⟨L, i, j, hij, rfl⟩
      · left
        rw [hside Y hY] at hRX
        rcases Sym2.eq_iff.1 hRX with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · rfl
        · have : structuralSide (labeledBundles G) (pSystem G) Xᶜ =
              (structuralSide (labeledBundles G) (pSystem G) X)ᶜ := by
            ext p
            exact Set.ext_iff.1 (bundleSide_compl h hX) p.toBundle
          rw [Set.mem_singleton_iff, this, compl_compl, Sym2.eq_swap]
      · right
        have hs : Saturated L.1 X := saturated_of_arcUnion_eq (D := D) (by rw [← harc, hRX])
        rcases h.mem_of_saturated L.2.1 hX hs with hXL | hXL
        · exact Or.inr ⟨L, (h.eq_branches_of_mem L.2.1 hXL).2, i, j, hij, rfl, hRX⟩
        · refine Or.inl ⟨L, ?_, i, j, hij, rfl, hRX⟩
          rw [(h.eq_branches_of_mem L.2.1 hXL).2, compl_compl]
    refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ?_
    refine (Set.ncard_union_le _ _).trans ?_
    have h₁ := Set.ncard_union_le (T (branches (pSystem G) X)) (T (branches (pSystem G) Xᶜ))
    have h₂ := hT (branches (pSystem G) X)
    have h₃ := hT (branches (pSystem G) Xᶜ)
    rw [Set.ncard_singleton]
    omega

/-- **Main result** (`main`), p. 2. The plant is the structural graph of Section 5. The translation ends after
its construction, and does not contain the proof that it has the properties (a) and (b). -/
theorem main_result (G : WeightedGraph V E) (hG : G.Connected) (hw : G.Positive) :
    ∃ (W : Type u) (_ : Finite W) (Γ : SimpleGraph W) (φ : V → W), IsPlant Γ ∧
      (∀ v₁ v₂, φ v₁ = φ v₂ ↔ ∀ X, G.IsMinCut X → (v₁ ∈ X ↔ v₂ ∈ X)) ∧
      pullCut φ '' (cPlant Γ G.minWeight).properCuts = G.minCuts := by
  obtain ⟨φ, -, h₁, h₂, -⟩ := structuralGraphOf_represents hG hw
  exact ⟨_, inferInstance, structuralGraphOf G, φ, (structuralGraphOf_isPlant hG hw).1, h₁, h₂⟩

/-- **The correspondence `φ*` is almost one-to-one** (`almost`), p. 2. The plant and the map can be chosen
so that each t-cut is the image of one proper cut, and each p-cut that of at most three: the bridge
of the p-cut, and the two edges at each of its ends that is on a cycle. -/
theorem main_result_almost_injective (G : WeightedGraph V E) (hG : G.Connected) (hw : G.Positive) :
    ∃ (W : Type u) (_ : Finite W) (Γ : SimpleGraph W) (φ : V → W), IsPlant Γ ∧
      (∀ v₁ v₂, φ v₁ = φ v₂ ↔ ∀ X, G.IsMinCut X → (v₁ ∈ X ↔ v₂ ∈ X)) ∧
      pullCut φ '' (cPlant Γ G.minWeight).properCuts = G.minCuts ∧
      (∀ X, G.IsTCut X → {R ∈ (cPlant Γ G.minWeight).properCuts | pullCut φ R = s(X, Xᶜ)}.ncard = 1) ∧
      (∀ X, G.IsPCut X → {R ∈ (cPlant Γ G.minWeight).properCuts | pullCut φ R = s(X, Xᶜ)}.ncard ≤ 3) := by
  obtain ⟨φ, -, h⟩ := structuralGraphOf_represents hG hw
  exact ⟨_, inferInstance, structuralGraphOf G, φ, (structuralGraphOf_isPlant hG hw).1, h⟩

end Dinitz1976
