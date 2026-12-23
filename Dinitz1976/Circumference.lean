module

public import Dinitz1976.Structural.Main
public import Dinitz1976.Traversal
public import Dinitz1976.Circumference.Pick
public import Dinitz1976.Circumference.Reduction
public import Mathlib.Topology.Instances.AddCircle.Real

/-! # The theorem on circumference disposition

The proof of the original, Section 7 (pp. 303-306): the theorem for an arbitrary plant
(`IsPlant.circumference`), by a regular plane drawing of the plant, its thickened region and the
boundary polygon, gives the theorem for a graph by the main result (`circumference_of_plants`). Another
argument, outside the chain of the paper's proofs, orders the vertices by a closed walk around the plant
(`circumference_of_traversal`). -/

@[expose] public section

namespace Dinitz1976

universe u v

variable {V : Type u} {E : Type v} [Finite V] [Finite E]

/-- The vertices can be numbered so that the sides of the minimum cuts are the arcs `(i, j]` and their
complements. -/
theorem exists_arc_order_minCuts (G : WeightedGraph V E) (hG : G.Connected) (hw : G.Positive) :
    ∃ r : V ≃ Fin (Nat.card V), ∀ X, G.IsMinCut X →
      ∃ i j, i < j ∧ (X = r ⁻¹' Set.Ioc i j ∨ X = (r ⁻¹' Set.Ioc i j)ᶜ) := by
  obtain ⟨W, _, Γ, φ, hΓ, -, h⟩ := main_result G hG hw
  obtain ⟨r, hr⟩ := exists_arc_order hΓ φ
  refine ⟨r, fun X hX => ?_⟩
  have hmem : s(X, Xᶜ) ∈ G.minCuts := ⟨X, hX, rfl⟩
  rw [← h] at hmem
  obtain ⟨_, ⟨S, hS, rfl⟩, he⟩ := hmem
  rw [pullCut_mk] at he
  rcases Sym2.eq_iff.1 he with ⟨h₁, -⟩ | ⟨-, h₂⟩
  · rw [← h₁]
    exact hr _ S hS (h₁ ▸ hX.1) (h₁ ▸ hX.2.1)
  · rw [← h₂, ← Set.preimage_compl]
    exact hr _ Sᶜ (WeightedGraph.isProperCut_compl_iff.2 hS)
      (by rw [Set.preimage_compl, h₂]; exact hX.1)
      (by rw [Set.preimage_compl, h₂]; exact hX.2.1)

/-- The two open arcs between the points `a < b` of `(0, 1]` on a circle of length `1`. -/
theorem mem_cIoo_coe_iff {a b t : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 1) (ht : 0 < t)
    (ht' : t < 1) :
    ((t : AddCircle (1 : ℝ)) ∈ Set.cIoo (a : AddCircle (1 : ℝ)) b ↔ a < t ∧ t < b) ∧
      ((t : AddCircle (1 : ℝ)) ∈ Set.cIoo (b : AddCircle (1 : ℝ)) a ↔ t < a ∨ b < t) := by
  have hbt : toIcoMod one_pos b t = if b ≤ t then t else t + 1 := by
    rw [toIcoMod_eq_iff]
    split_ifs with h
    · exact ⟨⟨h, by linarith⟩, 0, by simp⟩
    · exact ⟨⟨by linarith, by linarith⟩, -1, by simp⟩
  have hba : toIocMod one_pos b a = a + 1 := by
    rw [toIocMod_eq_iff]
    exact ⟨⟨by linarith, by linarith⟩, -1, by simp⟩
  have hat : toIcoMod one_pos a t = if a ≤ t then t else t + 1 := by
    rw [toIcoMod_eq_iff]
    split_ifs with h
    · exact ⟨⟨h, by linarith⟩, 0, by simp⟩
    · exact ⟨⟨by linarith, by linarith⟩, -1, by simp⟩
  have hab' : toIocMod one_pos a b = b := by
    rw [toIocMod_eq_iff]
    exact ⟨⟨hab, by linarith⟩, 0, by simp⟩
  have h₁ : btw (b : AddCircle (1 : ℝ)) t a ↔ toIcoMod one_pos b t ≤ toIocMod one_pos b a :=
    QuotientAddGroup.btw_coe_iff
  have h₂ : btw (a : AddCircle (1 : ℝ)) t b ↔ toIcoMod one_pos a t ≤ toIocMod one_pos a b :=
    QuotientAddGroup.btw_coe_iff
  rw [Set.mem_cIoo, Set.mem_cIoo, sbtw_iff_not_btw, sbtw_iff_not_btw, h₁, h₂, hbt, hba, hat, hab']
  constructor
  · split_ifs with h
    · exact ⟨fun h' => absurd (by linarith) h', fun h' => absurd h'.2 (not_lt.2 h)⟩
    · rw [not_le] at h ⊢
      exact ⟨fun h' => ⟨by linarith, h⟩, fun h' => by linarith [h'.1]⟩
  · split_ifs with h
    · rw [not_le]
      exact ⟨Or.inr, fun h' => h'.resolve_left (not_lt.2 h)⟩
    · rw [not_le] at h ⊢
      exact ⟨fun _ => Or.inl h, fun _ => by linarith⟩

/-- The theorem on circumference disposition by another argument, outside the chain of the paper's
proofs: a closed walk around the plant of the main result passes each vertex, and the vertices of `G`,
in the order of the first visits of their images (`exists_arc_order_minCuts`), are placed at the middles
of equal arcs of the circle. -/
theorem circumference_of_traversal (G : WeightedGraph V E) (hG : G.Connected) (hw : G.Positive) :
    ∃ p : V → AddCircle (1 : ℝ), Function.Injective p ∧ ∀ X, G.IsMinCut X →
      ∃ a b, a ≠ b ∧ p ⁻¹' Set.cIoo a b = X ∧ p ⁻¹' Set.cIoo b a = Xᶜ := by
  obtain ⟨n, r, hr⟩ : ∃ (n : ℕ) (r : V ≃ Fin n), ∀ X, G.IsMinCut X →
      ∃ i j, i < j ∧ (X = r ⁻¹' Set.Ioc i j ∨ X = (r ⁻¹' Set.Ioc i j)ᶜ) :=
    ⟨_, exists_arc_order_minCuts G hG hw⟩
  -- The vertex number `i` is placed at the middle of the `i`-th of `n` equal arcs.
  let q : V → ℝ := fun v => ((r v : ℕ) + 1 / 2) / n
  have hn0 : ∀ v : V, (0 : ℝ) < n := fun v => Nat.cast_pos.2 ((Nat.zero_le _).trans_lt (r v).isLt)
  have hq0 : ∀ v, 0 < q v := fun v => div_pos (by positivity) (hn0 v)
  have hq1 : ∀ v, q v < 1 := fun v => by
    rw [div_lt_one (hn0 v)]
    have : ((r v : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast (r v).isLt
    linarith
  have hlt : ∀ v (i : ℕ), ((i : ℝ) + 1) / n < q v ↔ i < (r v : ℕ) := fun v i => by
    rw [div_lt_div_iff_of_pos_right (hn0 v)]
    constructor
    · intro h
      by_contra hcon
      have : ((r v : ℕ) : ℝ) ≤ i := by exact_mod_cast not_lt.1 hcon
      linarith
    · intro h
      have : (i : ℝ) + 1 ≤ (r v : ℕ) := by exact_mod_cast h
      linarith
  have hgt : ∀ v (i : ℕ), q v < ((i : ℝ) + 1) / n ↔ (r v : ℕ) ≤ i := fun v i => by
    rw [div_lt_div_iff_of_pos_right (hn0 v)]
    constructor
    · intro h
      by_contra hcon
      have : (i : ℝ) + 1 ≤ (r v : ℕ) := by exact_mod_cast not_le.1 hcon
      linarith
    · intro h
      have : ((r v : ℕ) : ℝ) ≤ i := by exact_mod_cast h
      linarith
  refine ⟨fun v => (q v : AddCircle (1 : ℝ)), fun u v huv => ?_, fun X hX => ?_⟩
  · have : q u = q v := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0)
      ⟨(hq0 u).le, by simpa using hq1 u⟩ ⟨(hq0 v).le, by simpa using hq1 v⟩).1 huv
    have h' : ((r u : ℕ) : ℝ) = (r v : ℕ) := by
      have := (div_left_inj₀ (hn0 u).ne').1 this
      linarith
    exact r.injective (Fin.ext (by exact_mod_cast h'))
  · obtain ⟨i, j, hij, h⟩ := hr X hX
    obtain ⟨v₀, -⟩ := hX.1
    have hij' : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast hij
    have hj : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
    have ha : (0 : ℝ) < ((i : ℕ) + 1) / n := div_pos (by positivity) (hn0 v₀)
    have hab : (((i : ℕ) : ℝ) + 1) / n < ((j : ℕ) + 1) / n :=
      (div_lt_div_iff_of_pos_right (hn0 v₀)).2 (by linarith)
    have hb : (((j : ℕ) : ℝ) + 1) / n ≤ 1 := (div_le_one (hn0 v₀)).2 hj
    have hne : (((((i : ℕ) : ℝ) + 1) / n : ℝ) : AddCircle (1 : ℝ)) ≠
        ((((j : ℕ) : ℝ) + 1) / n : ℝ) := by
      rw [ne_eq, AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := (((i : ℕ) : ℝ) + 1) / n)
        ⟨le_rfl, by linarith⟩ ⟨hab.le, by linarith⟩]
      exact hab.ne
    have h₁ : (fun v => (q v : AddCircle (1 : ℝ))) ⁻¹' Set.cIoo
        (((((i : ℕ) : ℝ) + 1) / n : ℝ) : AddCircle (1 : ℝ)) ((((j : ℕ) : ℝ) + 1) / n : ℝ) =
          r ⁻¹' Set.Ioc i j := by
      ext v
      rw [Set.mem_preimage, (mem_cIoo_coe_iff ha hab hb (hq0 v) (hq1 v)).1, hlt, hgt]
      rfl
    have h₂ : (fun v => (q v : AddCircle (1 : ℝ))) ⁻¹' Set.cIoo
        (((((j : ℕ) : ℝ) + 1) / n : ℝ) : AddCircle (1 : ℝ)) ((((i : ℕ) : ℝ) + 1) / n : ℝ) =
          (r ⁻¹' Set.Ioc i j)ᶜ := by
      ext v
      rw [Set.mem_preimage, (mem_cIoo_coe_iff ha hab hb (hq0 v) (hq1 v)).2, hlt, hgt, Set.mem_compl_iff,
        Set.mem_preimage, Set.mem_Ioc, Fin.lt_def, Fin.le_def]
      omega
    rcases h with rfl | rfl
    · exact ⟨_, _, hne, h₁, h₂⟩
    · exact ⟨_, _, hne.symm, h₂, by rw [h₁, compl_compl]⟩

/-- **Theorem on circumference disposition** (`circumference`), p. 2. The vertices can be placed at
distinct points of a circle so that the two sides of each minimum cut are the vertices on the two open
arcs between two points of the circle. The translation says that the main result implies the theorem
and does not contain the proof; the proof is that of the Russian original, Section 7, pp. 303-306. The
theorem is proved for an arbitrary plant (`IsPlant.circumference`): a regular plane representation of
the plant (`IsPlant.exists_isRegular`, from its planarity `IsPlant.nonempty_planeDrawing`), thickened
into a region bounded by a polygon homeomorphic to the circle (`IsPlant.thick`), whose two arcs between
the ends of a cross-cut carry the vertices of the two sides of a proper cut (`IsPlant.cut_parts`). The
main result brings it to `G` (`circumference_of_plants`). -/
theorem circumference (G : WeightedGraph V E) (hG : G.Connected) (hw : G.Positive) :
    ∃ p : V → AddCircle (1 : ℝ), Function.Injective p ∧ ∀ X, G.IsMinCut X →
      ∃ a b, a ≠ b ∧ p ⁻¹' Set.cIoo a b = X ∧ p ⁻¹' Set.cIoo b a = Xᶜ :=
  circumference_of_plants (fun _ _ _ hΓ c => hΓ.circumference c) G hG hw

end Dinitz1976
