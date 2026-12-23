module

public import Dinitz1976.Structural.Main
public import Dinitz1976.Basic.Topology.Instances.AddCircle

/-! # Section 7: the theorem for a graph from the theorem for plants

Pp. 303-304 of the original. The theorem on circumference disposition is proved for an arbitrary plant
and its proper cuts; for a graph `G` it then follows from the main result. Let `Γ` be the plant of `G`
and `τ` the placement of its vertices on the circle. Choose for each vertex `v` of `Γ` a small arc
interval, the intervals pairwise disjoint, and place in the interval of `v` the vertices of `φ⁻¹(v)`
in any way. A minimum cut `R` of `G` is `φ*(R')` for a proper cut `R'` of `Γ` (property (b) of the main
result); `R'` is given by two arcs of the circle, so `R` is given by the same two arcs, up to a small
change.

Here the interval of `v` is the arc from the point of `v` of a length `δ` smaller than the distances
between the points of the vertices, and between them and the ends of the arcs of the proper cuts, of
which there are finitely many: each interval then lies in the arc of the point of its vertex, and the
arcs need no change. -/

@[expose] public noncomputable section

open Set

namespace Dinitz1976

universe u v

variable {V : Type u} {E : Type v} [Finite V] [Finite E]

/-- For a finite set of real numbers there is a positive number no greater than the distance
between any two of them. -/
theorem exists_pos_le_abs_sub {F : Set ℝ} (hF : F.Finite) :
    ∃ δ > 0, ∀ x ∈ F, ∀ y ∈ F, x ≠ y → δ ≤ |x - y| := by
  set D := (fun q : ℝ × ℝ => |q.1 - q.2|) '' {q ∈ F ×ˢ F | q.1 ≠ q.2}
  have hD : D.Finite := ((hF.prod hF).subset (sep_subset _ _)).image _
  rcases D.eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun x hx y hy hxy => ?_⟩
    have : |x - y| ∈ D := ⟨(x, y), ⟨⟨hx, hy⟩, hxy⟩, rfl⟩
    rw [h] at this
    exact absurd this (notMem_empty _)
  · obtain ⟨_, ⟨q, ⟨-, hq⟩, rfl⟩, hmin⟩ := exists_min_image D id hD h
    exact ⟨_, abs_pos.2 (sub_ne_zero.2 hq), fun x hx y hy hxy =>
      hmin _ ⟨(x, y), ⟨⟨hx, hy⟩, hxy⟩, rfl⟩⟩

/-- **The theorem for a graph from the theorem for plants** (`circumference-reduction`), pp. 303-304. If
the vertices of every finite plant can be placed at distinct points of a circle so that the sides of
each proper cut are the vertices on the two open arcs between two points, then so can the vertices of
`G`, with its minimum cuts. The proof applies the hypothesis to the plant `Γ` of the main result
(`main_result`), and places the vertices of `φ⁻¹(v)` in a small arc interval at the point of `v`. -/
theorem circumference_of_plants
    (hplant : ∀ (W : Type u) [Finite W] (Γ : SimpleGraph W), IsPlant Γ → ∀ c : ℝ,
      ∃ P : W → AddCircle (1 : ℝ), Function.Injective P ∧ ∀ S, (cPlant Γ c).IsProperCut S →
        ∃ a b, a ≠ b ∧ P ⁻¹' cIoo a b = S ∧ P ⁻¹' cIoo b a = Sᶜ)
    (G : WeightedGraph V E) (hG : G.Connected) (hw : G.Positive) :
    ∃ p : V → AddCircle (1 : ℝ), Function.Injective p ∧ ∀ X, G.IsMinCut X →
      ∃ a b, a ≠ b ∧ p ⁻¹' cIoo a b = X ∧ p ⁻¹' cIoo b a = Xᶜ := by
  classical
  obtain ⟨W, _, Γ, φ, hΓ, -, hb⟩ := main_result G hG hw
  obtain ⟨P, -, hcut⟩ := hplant W Γ hΓ G.minWeight
  -- The two points of the arcs of each proper cut, and the representatives in `[0, 1)`.
  choose! A B hAB hA hB using hcut
  choose rep h0 h1 hrep using AddCircle.exists_coe_eq
  have hrepinj : ∀ {z w : AddCircle (1 : ℝ)}, rep z = rep w → z = w := fun {z w} h => by
    rw [← hrep z, ← hrep w, h]
  -- The length `δ` of the intervals: at most the distance between two of the points of the
  -- vertices and the ends of the arcs, and between them and `1`.
  set F : Set ℝ := range (fun w => rep (P w)) ∪ range (fun S => rep (A S)) ∪
    range (fun S => rep (B S)) ∪ {1} with hFdef
  have hF : F.Finite :=
    (((finite_range _).union (finite_range _)).union (finite_range _)).union (finite_singleton _)
  obtain ⟨δ, hδ, hδF⟩ := exists_pos_le_abs_sub hF
  have hPF : ∀ w, rep (P w) ∈ F := fun w => Or.inl (Or.inl (Or.inl ⟨w, rfl⟩))
  have hAF : ∀ S, rep (A S) ∈ F := fun S => Or.inl (Or.inl (Or.inr ⟨S, rfl⟩))
  have hBF : ∀ S, rep (B S) ∈ F := fun S => Or.inl (Or.inr ⟨S, rfl⟩)
  have h1F : (1 : ℝ) ∈ F := Or.inr rfl
  -- The vertices of `φ⁻¹(w)` in the interval of length `δ` from the point of `w`.
  let e : V ≃ Fin (Nat.card V) := Finite.equivFin V
  let t : V → ℝ := fun v => (e v : ℕ) / (Nat.card V : ℝ)
  have ht : ∀ v, 0 ≤ t v ∧ t v < 1 := fun v => by
    have hn : (0 : ℝ) < Nat.card V := Nat.cast_pos.2 ((Nat.zero_le _).trans_lt (e v).isLt)
    refine ⟨by positivity, (div_lt_one hn).2 (by exact_mod_cast (e v).isLt)⟩
  have htinj : Function.Injective t := fun u v h => by
    have hn : (Nat.card V : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 ((Nat.zero_le _).trans_lt (e u).isLt).ne'
    have : ((e u : ℕ) : ℝ) = (e v : ℕ) := (div_left_inj₀ hn).1 h
    exact e.injective (Fin.ext (by exact_mod_cast this))
  let y : V → ℝ := fun v => rep (P (φ v)) + δ * t v
  have hy0 : ∀ v, rep (P (φ v)) ≤ y v := fun v => le_add_of_nonneg_right (mul_nonneg hδ.le (ht v).1)
  have hy1 : ∀ v, y v < rep (P (φ v)) + δ := fun v => by
    have := mul_lt_mul_of_pos_left (ht v).2 hδ
    simp only [y]
    linarith
  have hyI : ∀ v, y v ∈ Ico (0 : ℝ) 1 := fun v => by
    have h1' : δ ≤ |rep (P (φ v)) - 1| := hδF _ (hPF _) _ h1F (h1 _).ne
    rw [abs_of_neg (by linarith [h1 (P (φ v))])] at h1'
    exact ⟨(h0 _).trans (hy0 v), by linarith [hy1 v]⟩
  refine ⟨fun v => (y v : AddCircle (1 : ℝ)), fun u v huv => ?_, fun X hX => ?_⟩
  · -- Two vertices with distinct images in `Γ` are in disjoint intervals.
    have hyuv : y u = y v := AddCircle.coe_injOn_Ico (hyI u) (hyI v) huv
    by_cases hφ : rep (P (φ u)) = rep (P (φ v))
    · simp only [y, hφ, add_right_inj, mul_right_inj' hδ.ne'] at hyuv
      exact htinj hyuv
    · have hd := hδF _ (hPF _) _ (hPF _) hφ
      have hu := ht u
      have hv := ht v
      simp only [y] at hyuv
      rcases lt_or_gt_of_ne hφ with h | h
      · rw [abs_of_neg (by linarith)] at hd
        nlinarith
      · rw [abs_of_pos (by linarith)] at hd
        nlinarith
  -- A minimum cut is `φ*` of a proper cut of `Γ` (property (b) of the main result).
  obtain ⟨S, hS, rfl⟩ : ∃ S, (cPlant Γ G.minWeight).IsProperCut S ∧ X = φ ⁻¹' S := by
    have hmem : s(X, Xᶜ) ∈ G.minCuts := ⟨X, hX, rfl⟩
    rw [← hb] at hmem
    obtain ⟨_, ⟨S, hS, rfl⟩, he⟩ := hmem
    rw [pullCut_mk] at he
    rcases Sym2.eq_iff.1 he with ⟨h₁, -⟩ | ⟨-, h₂⟩
    · exact ⟨S, hS, h₁.symm⟩
    · exact ⟨Sᶜ, WeightedGraph.isProperCut_compl_iff.2 hS, by rw [preimage_compl, h₂]⟩
  -- Each interval lies in the open arc of the point of its vertex.
  have hmemc : ∀ (s : ℝ) (z w : AddCircle (1 : ℝ)), z ≠ w → s ∈ Ico (0 : ℝ) 1 →
      ((s : AddCircle (1 : ℝ)) ∈ cIoo z w ↔
        (rep z < rep w ∧ rep z < s ∧ s < rep w) ∨ (rep w < rep z ∧ (s < rep w ∨ rep z < s))) := by
    intro s z w hzw hs
    have := AddCircle.mem_cIoo_coe_iff_of_mem_Ico ⟨h0 z, h1 z⟩ ⟨h0 w, h1 w⟩
      (fun h => hzw (hrepinj h)) hs
    rwa [hrep z, hrep w] at this
  have hnear : ∀ v (r : ℝ), r ∈ F → rep (P (φ v)) ≠ r →
      (r < y v ↔ r < rep (P (φ v))) ∧ (y v < r ↔ rep (P (φ v)) < r) := by
    intro v r hr hne
    have hd := hδF _ (hPF _) _ hr hne
    have := hy0 v
    have := hy1 v
    rcases lt_or_gt_of_ne hne with h | h
    · rw [abs_of_neg (by linarith)] at hd
      exact ⟨iff_of_false (by linarith) (by linarith), iff_of_true (by linarith) h⟩
    · exact ⟨iff_of_true (by linarith) h, iff_of_false (by linarith) (by linarith)⟩
  have hkey : ∀ v (a b : AddCircle (1 : ℝ)), a ≠ b → rep a ∈ F → rep b ∈ F → P (φ v) ≠ a →
      P (φ v) ≠ b → ((y v : AddCircle (1 : ℝ)) ∈ cIoo a b ↔ P (φ v) ∈ cIoo a b) := by
    intro v a b hab ha hb hva hvb
    have hxa : rep (P (φ v)) ≠ rep a := fun h => hva (hrepinj h)
    have hxb : rep (P (φ v)) ≠ rep b := fun h => hvb (hrepinj h)
    obtain ⟨ha₁, ha₂⟩ := hnear v _ ha hxa
    obtain ⟨hb₁, hb₂⟩ := hnear v _ hb hxb
    rw [hmemc _ _ _ hab (hyI v), ← hrep (P (φ v)), hmemc _ _ _ hab ⟨h0 _, h1 _⟩, ha₁, hb₂]
  -- The ends of the arcs are not points of vertices.
  have hPS : ∀ w, P w ∈ cIoo (A S) (B S) ∨ P w ∈ cIoo (B S) (A S) := fun w => by
    by_cases hw : w ∈ S
    · exact Or.inl (show w ∈ P ⁻¹' cIoo (A S) (B S) by rw [hA S hS]; exact hw)
    · exact Or.inr (show w ∈ P ⁻¹' cIoo (B S) (A S) by rw [hB S hS]; exact hw)
  have hnotA : ∀ w, P w ≠ A S := fun w h => by
    rcases hPS w with h' | h' <;> rw [h] at h'
    · exact sbtw_irrefl_left (mem_cIoo.1 h')
    · exact sbtw_irrefl_right (mem_cIoo.1 h')
  have hnotB : ∀ w, P w ≠ B S := fun w h => by
    rcases hPS w with h' | h' <;> rw [h] at h'
    · exact sbtw_irrefl_right (mem_cIoo.1 h')
    · exact sbtw_irrefl_left (mem_cIoo.1 h')
  refine ⟨A S, B S, hAB S hS, ?_, ?_⟩
  · ext v
    rw [mem_preimage, hkey v _ _ (hAB S hS) (hAF S) (hBF S) (hnotA _) (hnotB _), ← mem_preimage,
      hA S hS]
    rfl
  · ext v
    rw [mem_preimage, hkey v _ _ (hAB S hS).symm (hBF S) (hAF S) (hnotB _) (hnotA _),
      ← mem_preimage, hB S hS]
    rfl

end Dinitz1976
