module

public import Dinitz1976.Circumference
public import Mathlib.Algebra.BigOperators.Intervals

/-! # The theorem on the number of minimum cuts

In the cyclic order of the vertices, a minimum cut is given by the two gaps between the vertices of its
sides, so that there are at most as many as pairs of gaps. -/

@[expose] public section

namespace Dinitz1976

universe u v

/-! ### Pairs of gaps -/

/-- The pairs `i < j` of numbers less than `n`. -/
def gapPairs (n : ℕ) : Finset (Σ _ : Fin n, Fin n) := Finset.univ.sigma fun j => Finset.Iio j

theorem mem_gapPairs {n : ℕ} {q : Σ _ : Fin n, Fin n} : q ∈ gapPairs n ↔ q.2 < q.1 := by
  simp [gapPairs]

theorem card_gapPairs (n : ℕ) : (gapPairs n).card = n * (n - 1) / 2 := by
  rw [gapPairs, Finset.card_sigma]
  simp only [Fin.card_Iio]
  rw [Fin.sum_univ_eq_sum_range (fun i => i) n, Finset.sum_range_id]

variable {V : Type u} {E : Type v}

/-- The cut between the arc `(i, j]` and the rest, for the pair `⟨j, i⟩`. -/
def gapCut {n : ℕ} (r : V ≃ Fin n) (q : Σ _ : Fin n, Fin n) : Sym2 (Set V) :=
  s(r ⁻¹' Set.Ioc q.2 q.1, (r ⁻¹' Set.Ioc q.2 q.1)ᶜ)

/-- Different pairs of gaps give different cuts. -/
theorem gapCut_injOn {n : ℕ} (r : V ≃ Fin n) : Set.InjOn (gapCut r) (gapPairs n) := by
  rintro ⟨j, i⟩ hij ⟨j', i'⟩ hij' h
  have hij : i < j := mem_gapPairs.1 hij
  have hij' : i' < j' := mem_gapPairs.1 hij'
  have hset : ∀ {S T : Set (Fin n)}, r ⁻¹' S = r ⁻¹' T → S = T := fun h =>
    r.surjective.preimage_injective h
  rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨h, -⟩
  · have key := Set.ext_iff.1 (hset h)
    simp only [Set.mem_Ioc] at key
    have h₁ := (key j).1 ⟨hij, le_rfl⟩
    have h₂ := (key j').2 ⟨hij', le_rfl⟩
    have hj : j = j' := le_antisymm h₁.2 h₂.2
    have hi : i = i' := by
      rcases lt_trichotomy i i' with h' | h' | h'
      · exact absurd ((key i').1 ⟨h', h₁.1.le⟩).1 (lt_irrefl _)
      · exact h'
      · exact absurd ((key i).2 ⟨h', h₂.1.le⟩).1 (lt_irrefl _)
    rw [hi, hj]
  · -- The number `0` is in no arc.
    exfalso
    rw [← Set.preimage_compl] at h
    have key := Set.ext_iff.1 (hset h) ⟨0, i.pos⟩
    simp only [Set.mem_Ioc, Set.mem_compl_iff, Fin.lt_def, not_lt_zero, false_and, not_false_iff,
      iff_true] at key

theorem ncard_image_gapCut {n : ℕ} (r : V ≃ Fin n) :
    (gapCut r '' (gapPairs n : Set (Σ _ : Fin n, Fin n))).ncard = n * (n - 1) / 2 := by
  rw [(gapCut_injOn r).ncard_image, Set.ncard_coe_finset, card_gapPairs]

variable [Finite V]

omit [Finite V] in
theorem minCuts_subset_image {G : WeightedGraph V E} {n : ℕ} {r : V ≃ Fin n}
    (hr : ∀ X, G.IsMinCut X → ∃ i j, i < j ∧ (X = r ⁻¹' Set.Ioc i j ∨ X = (r ⁻¹' Set.Ioc i j)ᶜ)) :
    G.minCuts ⊆ gapCut r '' (gapPairs n : Set (Σ _ : Fin n, Fin n)) := by
  rintro _ ⟨X, hX, rfl⟩
  obtain ⟨i, j, hij, rfl | rfl⟩ := hr X hX
  · exact ⟨⟨j, i⟩, mem_gapPairs.2 hij, rfl⟩
  · exact ⟨⟨j, i⟩, mem_gapPairs.2 hij, by rw [compl_compl, Sym2.eq_swap]; rfl⟩

omit [Finite V] in
/-- A set of `V` whose keys, in an injective map to `ℝ`, form an interval is, in the order of the keys,
an arc `(i, j]` or the complement of one. -/
theorem exists_Ioc_of_key {n : ℕ} {key : V → ℝ} {r : V ≃ Fin n}
    (hmono : ∀ {u v : V}, r u ≤ r v → key u ≤ key v) {T : Set V} (hT : T.Nonempty) (hTc : Tᶜ.Nonempty)
    (hconv : ∀ u v w, key u ≤ key v → key v ≤ key w → u ∈ T → w ∈ T → v ∈ T) :
    ∃ i j, i < j ∧ (T = r ⁻¹' Set.Ioc i j ∨ T = (r ⁻¹' Set.Ioc i j)ᶜ) := by
  obtain ⟨i, j, hij, h⟩ := exists_Ioc_of_convex (hT.image r)
    (by rw [← Set.image_compl_eq r.bijective]; exact hTc.image _) (by
      rintro _ v _ huv hvw ⟨u, hu, rfl⟩ ⟨w, hw, rfl⟩
      obtain ⟨v, rfl⟩ := r.surjective v
      exact ⟨v, hconv u v w (hmono huv) (hmono hvw) hu hw, rfl⟩)
  refine ⟨i, j, hij, ?_⟩
  rw [← Set.preimage_image_eq T r.injective, ← Set.preimage_compl]
  exact h.imp (fun h => by rw [h]) (fun h => by rw [h])

/-- **The order of the points on the circle.** For distinct points of the vertices on the circle, the
vertices can be numbered, in the order of the representatives in `[0, 1)` of their points, so that the
vertices on an open arc, when they are neither none nor all, are an arc `(i, j]` or the complement of
one. -/
theorem exists_arc_order_of_circle (p : V → AddCircle (1 : ℝ)) (hp : Function.Injective p) :
    ∃ r : V ≃ Fin (Nat.card V), ∀ a b, (p ⁻¹' Set.cIoo a b).Nonempty →
      (p ⁻¹' Set.cIoo a b)ᶜ.Nonempty →
        ∃ i j, i < j ∧ (p ⁻¹' Set.cIoo a b = r ⁻¹' Set.Ioc i j ∨
          p ⁻¹' Set.cIoo a b = (r ⁻¹' Set.Ioc i j)ᶜ) := by
  classical
  choose rep h0 h1 hrep using AddCircle.exists_coe_eq
  let key : V → ℝ := fun v => rep (p v)
  have hkey : Function.Injective key := fun u v h =>
    hp (by rw [← hrep (p u), ← hrep (p v)]; exact congrArg _ h)
  let _ : LinearOrder V := LinearOrder.lift' key hkey
  let _ : Fintype V := Fintype.ofFinite V
  let r : V ≃o Fin (Nat.card V) :=
    (Fintype.orderIsoFinOfCardEq V Nat.card_eq_fintype_card.symm).symm
  have hmono : ∀ {u v : V}, r u ≤ r v → key u ≤ key v := fun h => r.le_iff_le.1 h
  refine ⟨r.toEquiv, fun a b hne hnec => ?_⟩
  have hab : a ≠ b := by
    rintro rfl
    obtain ⟨v, hv⟩ := hne
    exact sbtw_irrefl_left_right (Set.mem_cIoo.1 (Set.mem_preimage.1 hv))
  have hαβ : rep a ≠ rep b := fun h => hab (by rw [← hrep a, ← hrep b, h])
  have hmem : ∀ v, v ∈ p ⁻¹' Set.cIoo a b ↔ (rep a < rep b ∧ rep a < key v ∧ key v < rep b) ∨
      (rep b < rep a ∧ (key v < rep b ∨ rep a < key v)) := fun v => by
    have := AddCircle.mem_cIoo_coe_iff_of_mem_Ico ⟨h0 a, h1 a⟩ ⟨h0 b, h1 b⟩ hαβ ⟨h0 (p v), h1 (p v)⟩
    rwa [hrep a, hrep b, hrep (p v)] at this
  rcases lt_or_gt_of_ne hαβ with h | h
  · -- The arc does not pass `0`: its vertices are an interval of the order.
    have hc : ∀ v, v ∈ p ⁻¹' Set.cIoo a b ↔ rep a < key v ∧ key v < rep b := fun v => by
      rw [hmem]
      constructor
      · rintro (⟨-, h2, h3⟩ | ⟨h4, -⟩)
        · exact ⟨h2, h3⟩
        · exact absurd h4 h.not_gt
      · exact fun hv => Or.inl ⟨h, hv⟩
    exact exists_Ioc_of_key (r := r.toEquiv) hmono hne hnec fun u v w huv hvw hu hw => by
      rw [hc] at hu hw ⊢
      exact ⟨hu.1.trans_le huv, hvw.trans_lt hw.2⟩
  · -- The arc passes `0`: the other vertices are an interval of the order.
    have hc : ∀ v, v ∈ (p ⁻¹' Set.cIoo a b)ᶜ ↔ rep b ≤ key v ∧ key v ≤ rep a := fun v => by
      rw [Set.mem_compl_iff, hmem]
      constructor
      · intro hv
        by_contra hc
        rw [not_and_or, not_le, not_le] at hc
        exact hv (Or.inr ⟨h, hc⟩)
      · rintro ⟨h1, h2⟩ (⟨h3, -, -⟩ | ⟨-, h3 | h3⟩)
        · exact h.not_gt h3
        · exact h1.not_gt h3
        · exact h2.not_gt h3
    obtain ⟨i, j, hij, h'⟩ := exists_Ioc_of_key (r := r.toEquiv) hmono hnec (by rwa [compl_compl])
      fun u v w huv hvw hu hw => by
        rw [hc] at hu hw ⊢
        exact ⟨hu.1.trans huv, hvw.trans hw.2⟩
    refine ⟨i, j, hij, ?_⟩
    rcases h' with h' | h'
    · exact Or.inr (by rw [← h', compl_compl])
    · exact Or.inl (compl_inj_iff.1 h')

variable [Finite E]

/-- The vertices can be numbered so that the sides of the minimum cuts are the arcs `(i, j]` and their
complements: the order of their points on the circle of the theorem on circumference disposition. -/
theorem exists_arc_order_minCuts_of_circumference (G : WeightedGraph V E) (hG : G.Connected)
    (hw : G.Positive) :
    ∃ r : V ≃ Fin (Nat.card V), ∀ X, G.IsMinCut X →
      ∃ i j, i < j ∧ (X = r ⁻¹' Set.Ioc i j ∨ X = (r ⁻¹' Set.Ioc i j)ᶜ) := by
  obtain ⟨p, hp, h⟩ := circumference G hG hw
  obtain ⟨r, hr⟩ := exists_arc_order_of_circle p hp
  refine ⟨r, fun X hX => ?_⟩
  obtain ⟨a, b, -, hab, -⟩ := h X hX
  subst hab
  exact hr a b hX.1 hX.2.1

/-- **Theorem on the number of minimum cuts** (`number`), p. 292: the bound. The original states it as a
corollary of the theorem on circumference disposition, with no further argument. In the order of the points
of the vertices on the circle, a minimum cut is given by the two gaps between the vertices of its sides, and
there are `n (n - 1) / 2` pairs of gaps. -/
theorem number_le (G : WeightedGraph V E) (hG : G.Connected) (hw : G.Positive) :
    G.minCuts.ncard ≤ Nat.card V * (Nat.card V - 1) / 2 := by
  obtain ⟨r, hr⟩ := exists_arc_order_minCuts_of_circumference G hG hw
  rw [← ncard_image_gapCut r]
  exact Set.ncard_le_ncard (minCuts_subset_image hr) (Set.toFinite _)

/-! ### The cycle attains the bound -/

omit [Finite V] [Finite E] in
/-- A set of `ZMod n` that is neither empty nor full is left at some point. -/
theorem exists_mem_add_one_notMem {n : ℕ} [NeZero n] {X : Set (ZMod n)} (hX : X.Nonempty)
    (hXc : Xᶜ.Nonempty) : ∃ v ∈ X, v + 1 ∉ X := by
  by_contra hcon
  push Not at hcon
  obtain ⟨x, hx⟩ := hX
  obtain ⟨y, hy⟩ := hXc
  have key : ∀ m : ℕ, x + m ∈ X := by
    intro m
    induction m with
    | zero => simpa using hx
    | succ m ih =>
      have := hcon _ ih
      rwa [add_assoc, ← Nat.cast_succ] at this
  have := key (y - x).val
  rw [ZMod.natCast_zmod_val, add_sub_cancel] at this
  exact hy this

omit [Finite V] [Finite E] in
theorem weightedCycle_cutWeight {n : ℕ} [NeZero n] (w : ℝ) (X : Set (ZMod n)) :
    (weightedCycle n w).cutWeight X = {v | Sym2.Crosses X s(v, v + 1)}.ncard * w := by
  change ∑ᶠ e ∈ {v | Sym2.Crosses X s(v, v + 1)}, w = _
  rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _), Finset.sum_const, nsmul_eq_mul,
    Set.ncard_eq_toFinset_card _ (Set.toFinite _)]

omit [Finite V] [Finite E] in
/-- Every cut of the cycle has two edges or more. -/
theorem two_le_ncard_crosses {n : ℕ} [NeZero n] {X : Set (ZMod n)} (hX : X.Nonempty)
    (hXc : Xᶜ.Nonempty) : 2 ≤ {v | Sym2.Crosses X s(v, v + 1)}.ncard := by
  obtain ⟨v, hv, hv'⟩ := exists_mem_add_one_notMem hX hXc
  obtain ⟨u, hu, hu'⟩ := exists_mem_add_one_notMem hXc (by rwa [compl_compl])
  refine (Set.one_lt_ncard (Set.toFinite _)).2 ⟨v, ?_, u, ?_, fun h => hu (h ▸ hv)⟩
  · rw [Set.mem_ofPred_eq, Sym2.crosses_mk]
    tauto
  · rw [Set.mem_ofPred_eq, Sym2.crosses_mk]
    rw [Set.mem_compl_iff] at hu hu'
    tauto

omit [Finite V] in
theorem ncard_pair_le (a b : V) : ({a, b} : Set V).ncard ≤ 2 :=
  (Set.ncard_insert_le a {b}).trans (by rw [Set.ncard_singleton])

/-- **Theorem on the number of minimum cuts** (`number-attained`), p. 292: the cycle whose edges have equal
weights attains the bound. -/
theorem number_weightedCycle {n : ℕ} (hn : 0 < n) {w : ℝ} (hw : 0 < w) :
    (weightedCycle n w).minCuts.ncard = n * (n - 1) / 2 := by
  have : NeZero n := ⟨hn.ne'⟩
  have hconn : (weightedCycle n w).Connected := by
    refine WeightedGraph.connected_iff.2 ⟨⟨0⟩, fun X hX hXc => ?_⟩
    obtain ⟨v, hv, hv'⟩ := exists_mem_add_one_notMem hX hXc
    exact ⟨v, v, hv, v + 1, hv', rfl⟩
  refine le_antisymm ?_ ?_
  · have := number_le (weightedCycle n w) hconn fun _ => hw
    rwa [Nat.card_zmod] at this
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [← ncard_image_gapCut (Equiv.refl (Fin (m + 1)))]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro _ ⟨⟨j, i⟩, hij, rfl⟩
    have hij : i < j := mem_gapPairs.1 hij
    have hmin : (weightedCycle (m + 1) w).IsMinCut (Set.Ioc (α := Fin (m + 1)) i j) := by
      refine ⟨⟨j, hij, le_rfl⟩, ⟨i, fun h => lt_irrefl _ h.1⟩, fun Y hY hYc => ?_⟩
      rw [weightedCycle_cutWeight w Y]
      refine (weightedCycle_cutWeight w _).trans_le (mul_le_mul_of_nonneg_right ?_ hw.le)
      -- The two edges at the ends of the arc are those of the cut.
      have hset : {v : ZMod (m + 1) | Sym2.Crosses (V := ZMod (m + 1)) (Set.Ioc (α := Fin (m + 1)) i j) s(v, v + 1)} =
          ({i, j} : Set (Fin (m + 1))) := by
        ext v
        exact crosses_arc_iff hij
      have h₁ : ({i, j} : Set (Fin (m + 1))).ncard ≤ 2 := ncard_pair_le i j
      have h₂ := two_le_ncard_crosses hY hYc
      rw [hset]
      exact_mod_cast h₁.trans h₂
    exact ⟨_, hmin, rfl⟩

/-! ### The graphs that attain the bound -/

omit [Finite E] [Finite V] in
theorem SameWeights.ncard_minCuts {V' E' : Type*} [Finite V'] [Finite E] [Finite E']
    {H : WeightedGraph V' E'} {G : WeightedGraph V E} {x : V' ≃ V}
    (h : WeightedGraph.SameWeights H G x) : G.minCuts.ncard = H.minCuts.ncard := by
  have : G.minCuts = Sym2.map (x '' ·) '' H.minCuts := by
    ext R
    constructor
    · rintro ⟨X, hX, rfl⟩
      obtain ⟨Y, rfl⟩ := x.surjective.image_surjective X
      refine ⟨s(Y, Yᶜ), ⟨Y, h.isMinCut_iff.1 hX, rfl⟩, ?_⟩
      rw [Sym2.map_mk, Set.image_compl_eq x.bijective]
    · rintro ⟨_, ⟨Y, hY, rfl⟩, rfl⟩
      exact ⟨x '' Y, h.isMinCut_iff.2 hY, by rw [Sym2.map_mk, Set.image_compl_eq x.bijective]⟩
  rw [this, Set.ncard_image_of_injective _ (Sym2.map.injective x.injective.image_injective)]

omit [Finite V] [Finite E] in
/-- The weight between two vertices of the cycle with `n` vertices. For `n = 2` its two edges join the
same vertices. -/
theorem weightedCycle_between {n : ℕ} (hn : n ≠ 2) (w : ℝ) {i j : ZMod n} (hij : i ≠ j) :
    ((j = i + 1 ∨ i = j + 1) → (weightedCycle n w).between {i} {j} = w) ∧
      (¬ (j = i + 1 ∨ i = j + 1) → (weightedCycle n w).between {i} {j} = 0) := by
  have hedges : (weightedCycle n w).edgesBetween {i} {j} =
      {v | (v = i ∧ j = i + 1) ∨ (v = j ∧ i = j + 1)} := by
    ext v
    constructor
    · rintro ⟨_, rfl, _, rfl, he⟩
      rcases Sym2.eq_iff.1 he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact Or.inl ⟨h₁, by rw [← h₂, ← h₁]⟩
      · exact Or.inr ⟨h₁, by rw [← h₂, ← h₁]⟩
    · rintro (⟨rfl, hj⟩ | ⟨rfl, hi⟩)
      · exact ⟨v, rfl, j, rfl, by rw [hj]; rfl⟩
      · exact ⟨i, rfl, v, rfl, by rw [hi]; exact Sym2.eq_swap⟩
  -- Both cannot happen, since `2 ≠ 0` in `ZMod n` for `n ≠ 2`, or else `n = 1` and `i = j`.
  have hnot : ¬ (j = i + 1 ∧ i = j + 1) := by
    rintro ⟨h₁, h₂⟩
    have h2 : ((2 : ℕ) : ZMod n) = 0 := by
      have h₃ : i = i + 1 + 1 := by rw [← h₁]; exact h₂
      have h₄ : (1 : ZMod n) + 1 = 0 := by
        have := h₃
        rw [add_assoc] at this
        exact (left_eq_add.1 this)
      rw [Nat.cast_ofNat, ← one_add_one_eq_two]
      exact h₄
    have hdvd := (ZMod.natCast_eq_zero_iff 2 n).1 h2
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    have hn0 : n ≠ 0 := by
      rintro rfl
      simp at hdvd
    obtain rfl : n = 1 := by omega
    exact hij (Subsingleton.elim _ _)
  change ((j = i + 1 ∨ i = j + 1) → ∑ᶠ e ∈ (weightedCycle n w).edgesBetween {i} {j}, w = w) ∧
    (¬ (j = i + 1 ∨ i = j + 1) → ∑ᶠ e ∈ (weightedCycle n w).edgesBetween {i} {j}, w = 0)
  rw [hedges]
  constructor
  · rintro (h | h)
    · have : {v | (v = i ∧ j = i + 1) ∨ (v = j ∧ i = j + 1)} = ({i} : Set (ZMod n)) := by
        ext v
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        tauto
      rw [this, finsum_mem_singleton]
    · have : {v | (v = i ∧ j = i + 1) ∨ (v = j ∧ i = j + 1)} = ({j} : Set (ZMod n)) := by
        ext v
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        tauto
      rw [this, finsum_mem_singleton]
  · intro h
    have : {v | (v = i ∧ j = i + 1) ∨ (v = j ∧ i = j + 1)} = (∅ : Set (ZMod n)) := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false]
      tauto
    rw [this, finsum_mem_empty]

omit [Finite V] [Finite E] in
/-- When all the pairs of gaps give minimum cuts, so do the pairs of cyclically consecutive vertices and
the single vertices. -/
theorem isMinCut_of_convex {G : WeightedGraph V E} {n : ℕ} {r : V ≃ Fin n}
    (hall : ∀ i j, i < j → G.IsMinCut (r ⁻¹' Set.Ioc i j)) {I : Set (Fin n)} (hI : I.Nonempty)
    (hIc : Iᶜ.Nonempty) (hconv : ∀ u v w, u ≤ v → v ≤ w → u ∈ I → w ∈ I → v ∈ I) :
    G.IsMinCut (r ⁻¹' I) := by
  obtain ⟨i, j, hij, rfl | rfl⟩ := exists_Ioc_of_convex hI hIc hconv
  · exact hall i j hij
  · rw [Set.preimage_compl]
    exact (hall i j hij).compl

omit [Finite V] in
/-- **The weights when every pair of gaps gives a minimum cut**, for three vertices or more: consecutive
vertices are joined with the weight `ĉ / 2`, and the others are not joined. -/
theorem between_of_forall_isMinCut {G : WeightedGraph V E} (hw : G.Positive) {k : ℕ}
    {r : V ≃ Fin (k + 3)} (hall : ∀ i j, i < j → G.IsMinCut (r ⁻¹' Set.Ioc i j)) (i : Fin (k + 3)) :
    G.between {r.symm i} {r.symm (i + 1)} = G.minWeight / 2 ∧
      ∀ j, j ≠ i → j ≠ i + 1 → i ≠ j + 1 → G.between {r.symm i} {r.symm j} = 0 := by
  have hsing : ∀ i, r ⁻¹' {i} = {r.symm i} := fun i => by
    ext v
    rw [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_singleton_iff, Equiv.eq_symm_apply]
  have hval : ∀ i : Fin (k + 3), ((i + 1 : Fin (k + 3)) : ℕ) =
      if (i : ℕ) = k + 2 then 0 else (i : ℕ) + 1 := by
    intro i
    rw [Fin.val_add_one]
    simp only [Fin.ext_iff, Fin.val_last]
  have hone : ∀ i, G.IsMinCut {r.symm i} := by
    intro i
    rw [← hsing]
    refine isMinCut_of_convex hall ⟨i, rfl⟩ ⟨i + 1, fun h => ?_⟩ ?_
    · have := Fin.ext_iff.1 (Set.mem_singleton_iff.1 h)
      rw [hval] at this
      split_ifs at this <;> omega
    · rintro u v w huv hvw rfl rfl
      exact le_antisymm hvw huv
  by_cases hk : k = 0
  · -- Three vertices: the three weights are determined by the three cuts of one vertex.
    subst hk
    have hfin : ∀ i : Fin 3, i + 1 ≠ i + 2 ∧ i + 1 + 1 = i + 2 ∧ i + 1 + 2 = i ∧ i + 2 + 1 = i ∧
        i + 2 + 2 = i + 1 := by decide
    refine ⟨?_, fun j h₁ h₂ h₃ => ?_⟩
    · have hcut : ∀ i : Fin 3, G.minWeight = G.between {r.symm i} {r.symm (i + 1)} +
          G.between {r.symm i} {r.symm (i + 2)} := by
        intro i
        have hc : ({r.symm i} : Set V)ᶜ = {r.symm (i + 1)} ∪ {r.symm (i + 2)} := by
          rw [← hsing, ← hsing, ← hsing, ← Set.preimage_compl, ← Set.preimage_union]
          congr 1
          ext z
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_union]
          revert i z
          decide
        rw [← (hone i).cutWeight_eq, WeightedGraph.cutWeight_eq_add hc]
        rw [Set.disjoint_singleton, ne_eq, r.symm.injective.eq_iff]
        exact (hfin i).1
      have h0 := hcut i
      have h1 := hcut (i + 1)
      have h2 := hcut (i + 2)
      obtain ⟨-, e₁, e₂, e₃, e₄⟩ := hfin i
      rw [e₁, e₂] at h1
      rw [e₃, e₄] at h2
      have c₁ := WeightedGraph.between_comm (G := G) {r.symm (i + 1)} {r.symm i}
      have c₂ := WeightedGraph.between_comm (G := G) {r.symm (i + 2)} {r.symm i}
      have c₃ := WeightedGraph.between_comm (G := G) {r.symm (i + 2)} {r.symm (i + 1)}
      linarith
    · exfalso
      revert i j
      decide
  · -- Four or more: the lemma on a quadrangle for `{i, i + 1}` and `{i - 1, i}`.
    have htwo : ∀ i : Fin (k + 3), G.IsMinCut (r ⁻¹' {i, i + 1}) := by
      intro i
      have hmem : ∀ z : Fin (k + 3), z ∈ ({i, i + 1} : Set (Fin (k + 3))) ↔
          (z : ℕ) = i ∨ (z : ℕ) = if (i : ℕ) = k + 2 then 0 else (i : ℕ) + 1 := fun z => by
        rw [Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff, Fin.ext_iff, hval]
      have hi := i.isLt
      by_cases hlast : (i : ℕ) = k + 2
      · rw [← WeightedGraph.isMinCut_compl_iff, ← Set.preimage_compl]
        refine isMinCut_of_convex hall ⟨⟨1, by omega⟩, ?_⟩ ⟨i, ?_⟩ ?_
        · rw [Set.mem_compl_iff, hmem]
          simp only [hlast, ite_true]
          omega
        · rw [compl_compl]
          exact Or.inl rfl
        · intro u v w huv hvw hu hw
          rw [Set.mem_compl_iff, hmem] at hu hw ⊢
          simp only [hlast, ite_true] at hu hw ⊢
          rw [Fin.le_def] at huv hvw
          have := w.isLt
          omega
      · refine isMinCut_of_convex hall ⟨i, Or.inl rfl⟩ ?_ ?_
        · by_cases h0 : (i : ℕ) = 0
          · refine ⟨⟨2, by omega⟩, ?_⟩
            rw [Set.mem_compl_iff, hmem]
            simp only [hlast, ite_false]
            omega
          · refine ⟨⟨0, by omega⟩, ?_⟩
            rw [Set.mem_compl_iff, hmem]
            simp only [hlast, ite_false]
            omega
        · intro u v w huv hvw hu hw
          rw [hmem] at hu hw ⊢
          simp only [hlast, ite_false] at hu hw ⊢
          rw [Fin.le_def] at huv hvw
          omega
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, (sub_add_cancel i 1).symm⟩
    have hi' := i'.isLt
    have v₁ := hval i'
    have v₂ := hval (i' + 1)
    rw [v₁] at v₂
    -- `X = {i, i + 1}` and `Y = {i - 1, i}`, with `i = i' + 1`.
    have hXY : ({i' + 1, i' + 1 + 1} : Set (Fin (k + 3))) ∩ {i', i' + 1} = {i' + 1} := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff, v₁, v₂]
      split_ifs <;> first | contradiction | omega
    have hXYc : ({i' + 1, i' + 1 + 1} : Set (Fin (k + 3))) ∩ {i', i' + 1}ᶜ = {i' + 1 + 1} := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_compl_iff,
        Fin.ext_iff, v₁, v₂]
      split_ifs <;> first | contradiction | omega
    have hXcY : ({i' + 1, i' + 1 + 1} : Set (Fin (k + 3)))ᶜ ∩ {i', i' + 1} = {i'} := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_compl_iff,
        Fin.ext_iff, v₁, v₂]
      split_ifs <;> first | contradiction | omega
    have hrest : (({i' + 1, i' + 1 + 1} : Set (Fin (k + 3)))ᶜ ∩ {i', i' + 1}ᶜ).Nonempty := by
      by_contra hcon
      rw [Set.not_nonempty_iff_eq_empty] at hcon
      have hcard : ({i', i' + 1, i' + 1 + 1} : Set (Fin (k + 3))) = Set.univ := by
        ext z
        have := Set.ext_iff.1 hcon z
        simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_compl_iff,
          Set.mem_empty_iff_false, iff_false, Set.mem_univ, iff_true] at this ⊢
        tauto
      have h₁ := Set.ncard_univ (Fin (k + 3))
      rw [← hcard, Nat.card_fin] at h₁
      have h₂ := Set.ncard_insert_le i' {i' + 1, i' + 1 + 1}
      have h₃ := ncard_pair_le (i' + 1) (i' + 1 + 1)
      omega
    have hne : ∀ {S : Set (Fin (k + 3))}, S.Nonempty → (r ⁻¹' S).Nonempty := fun h =>
      h.preimage r.surjective
    have hT : Transversal (r ⁻¹' {i' + 1, i' + 1 + 1}) (r ⁻¹' {i', i' + 1}) := by
      unfold Transversal
      rw [← Set.preimage_compl, ← Set.preimage_compl, ← Set.preimage_inter, ← Set.preimage_inter,
        ← Set.preimage_inter, ← Set.preimage_inter, hXY, hXYc, hXcY]
      exact ⟨hne ⟨_, rfl⟩, hne ⟨_, rfl⟩, hne ⟨_, rfl⟩, hne hrest⟩
    obtain ⟨⟨q₁, -, q₂, -⟩, -⟩ := quadrangle_of_transversal hw (htwo (i' + 1)) (htwo i') hT
    rw [← Set.preimage_compl, ← Set.preimage_compl, ← Set.preimage_inter, ← Set.preimage_inter, hXY,
      hsing] at q₁
    rw [← Set.preimage_compl, ← Set.preimage_inter, ← Set.preimage_inter, hXY, hXYc, hsing, hsing] at q₂
    refine ⟨q₂, fun j h₁ h₂ h₃ => ?_⟩
    rw [WeightedGraph.between_eq_zero_iff hw] at q₁ ⊢
    refine edgesBetween_eq_empty_of_subset q₁ subset_rfl ?_
    rintro _ rfl
    rw [Set.mem_preimage, Equiv.apply_symm_apply]
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨by tauto, ?_⟩
    rintro (rfl | rfl)
    · exact h₃ rfl
    · exact h₁ rfl

/-- **The graphs that attain the bound** (`fn1`), footnote 1, p. 292: they are the graphs that become a
cycle whose edges have the same weight when loops are ignored and parallel edges are merged into one edge,
whose weight is the sum of theirs. A single vertex, and two joined vertices, count as cycles here. The
footnote says that the theorem on circumference disposition and its proof given below (Section 7) show this,
and gives no argument. The proof here counts the pairs of gaps in the order of the vertices on the circle of
that theorem (`exists_arc_order_minCuts_of_circumference`). -/
theorem number_eq_iff (G : WeightedGraph V E) (hG : G.Connected) (hw : G.Positive) :
    G.minCuts.ncard = Nat.card V * (Nat.card V - 1) / 2 ↔
      ∃ (x : ZMod (Nat.card V) ≃ V) (w : ℝ), 0 < w ∧ ∀ i j, i ≠ j →
        ((j = i + 1 ∨ i = j + 1) → G.between {x i} {x j} = w) ∧
        (¬ (j = i + 1 ∨ i = j + 1) → G.between {x i} {x j} = 0) := by
  have hnonempty : Nonempty V := (WeightedGraph.connected_iff.1 hG).1
  obtain ⟨r, hr⟩ := exists_arc_order_minCuts_of_circumference G hG hw
  have hpos : 0 < Nat.card V := Nat.card_pos
  generalize Nat.card V = n at r hr hpos ⊢
  constructor
  · intro hcard
    -- All the pairs of gaps give minimum cuts.
    have himage : G.minCuts = gapCut r '' (gapPairs n : Set (Σ _ : Fin n, Fin n)) :=
      Set.eq_of_subset_of_ncard_le (minCuts_subset_image hr)
        (by rw [ncard_image_gapCut, hcard]) (Set.toFinite _)
    have hall : ∀ i j, i < j → G.IsMinCut (r ⁻¹' Set.Ioc i j) := by
      intro i j hij
      have hmem : gapCut r ⟨j, i⟩ ∈ G.minCuts :=
        himage ▸ Set.mem_image_of_mem _ (mem_gapPairs.2 hij)
      obtain ⟨X, hX, he⟩ := hmem
      rcases Sym2.eq_iff.1 he with ⟨h, -⟩ | ⟨h, -⟩
      · exact (h : r ⁻¹' Set.Ioc i j = X) ▸ hX
      · exact (h : r ⁻¹' Set.Ioc i j = Xᶜ) ▸ hX.compl
    match n, r, hall, hpos with
    | 1, r, _, _ => exact ⟨r.symm, 1, one_pos, fun i j hij => absurd (Subsingleton.elim (α := Fin 1) i j) hij⟩
    | 2, r, _, _ =>
      refine ⟨r.symm, G.between {r.symm 0} {r.symm 1}, ?_, ?_⟩
      · rw [WeightedGraph.between_pos_iff hw]
        have h01 : r.symm 1 ∈ ({r.symm 0} : Set V)ᶜ := fun h => by
          have := r.symm.injective h
          exact absurd this (by decide)
        obtain ⟨e, a, rfl, b, hb, he⟩ :=
          (WeightedGraph.connected_iff.1 hG).2 {r.symm 0} ⟨_, rfl⟩ ⟨_, h01⟩
        refine ⟨e, _, rfl, b, ?_, he⟩
        have hb' : r b ≠ 0 := fun h => hb (by rw [← h, Equiv.symm_apply_apply]; rfl)
        have : r b = 1 := by
          generalize r b = z at hb'
          revert z
          decide
        rw [Set.mem_singleton_iff, ← this, Equiv.symm_apply_apply]
      · have key : ∀ i j : Fin 2, i ≠ j → (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by decide
        have hadj : ∀ i j : Fin 2, i ≠ j → (j = i + 1 ∨ i = j + 1) := by decide
        intro i j hij
        refine ⟨fun _ => ?_, fun h => absurd (hadj i j hij) h⟩
        rcases key i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact WeightedGraph.between_comm _ _
    | k + 3, r, hall, _ =>
      have hbetween := between_of_forall_isMinCut hw hall
      refine ⟨r.symm, G.minWeight / 2, ?_, fun i j hij => ⟨?_, fun h => ?_⟩⟩
      · have h1 := hall 0 1 (by simp)
        rw [← h1.cutWeight_eq]
        exact half_pos (hG.cutWeight_pos hw h1.1 h1.2.1)
      · rintro (rfl | rfl)
        · exact (hbetween i).1
        · rw [WeightedGraph.between_comm]
          exact (hbetween j).1
      · rw [not_or] at h
        exact (hbetween i).2 j hij.symm h.1 h.2
  · rintro ⟨x, w, hw', hx⟩
    have : NeZero n := ⟨hpos.ne'⟩
    by_cases hn : n = 2
    · -- The cycle with two vertices has two parallel edges, each with half of the weight.
      subst hn
      rw [← number_weightedCycle (n := 2) two_pos (half_pos hw')]
      refine SameWeights.ncard_minCuts (x := x) fun i j hij => ?_
      have hadj : ∀ i j : ZMod 2, i ≠ j → j = i + 1 ∧ i = j + 1 := by decide
      obtain ⟨h₁, h₂⟩ := hadj i j hij
      rw [(hx i j hij).1 (Or.inl h₁)]
      have hedges : (weightedCycle 2 (w / 2)).edgesBetween {i} {j} = {i, j} := by
        ext v
        constructor
        · rintro ⟨_, rfl, _, rfl, he⟩
          rcases Sym2.eq_iff.1 he with ⟨h, -⟩ | ⟨h, -⟩
          · exact Or.inl h
          · exact Or.inr h
        · rintro (rfl | rfl)
          · exact ⟨v, rfl, j, rfl, by rw [h₁]; rfl⟩
          · exact ⟨i, rfl, v, rfl, by rw [h₂]; exact Sym2.eq_swap⟩
      rw [WeightedGraph.between, hedges, finsum_mem_pair hij]
      exact (add_halves w).symm
    · rw [← number_weightedCycle hpos hw']
      refine SameWeights.ncard_minCuts (x := x) fun i j hij => ?_
      by_cases h : j = i + 1 ∨ i = j + 1
      · rw [(hx i j hij).1 h, (weightedCycle_between hn w hij).1 h]
      · rw [(hx i j hij).2 h, (weightedCycle_between hn w hij).2 h]

end Dinitz1976
