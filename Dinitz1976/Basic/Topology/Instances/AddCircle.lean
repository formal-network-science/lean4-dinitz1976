module

public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.Algebra.Group.Quotient

/-! # Open arcs of the circle of length one

The circle `AddCircle 1` has its circular order: `Set.cIoo a b` is the open arc from `a` to `b`. Every
point of the circle is the image of a real number of `[0, 1)`, and the open arc between two distinct
points is the image of an open interval of the real line.

* `Set.disjoint_cIoo_cIoo`, `Set.cIoo_union_cIoo`: in a circular order, the two open arcs between `a`
  and `b` are disjoint, and they cover all but `a` and `b` when `a ≠ b`.
* `AddCircle.exists_coe_eq`: every point of the circle is the image of a number of `[0, 1)`.
* `AddCircle.mem_cIoo_coe_iff_of_lt`, `AddCircle.mem_cIoo_coe_iff_of_mem_Ico`: membership in an open
  arc, for the images of numbers of `[0, 1)`.
* `AddCircle.exists_cIoo_eq_image`, `AddCircle.isOpen_cIoo`, `AddCircle.isConnected_cIoo`: an open
  arc between two distinct points is the image of an open interval, hence open and connected. -/

@[expose] public section

open Set

namespace Set

variable {α : Type*}

/-- The two open arcs between two points of a circular order are disjoint. -/
theorem disjoint_cIoo_cIoo [CircularPreorder α] (a b : α) : Disjoint (cIoo a b) (cIoo b a) :=
  disjoint_left.2 fun _ h₁ h₂ => sbtw_asymm h₁ h₂

/-- The two open arcs between two distinct points of a circular order cover the other points. -/
theorem cIoo_union_cIoo [CircularOrder α] {a b : α} (hab : a ≠ b) :
    cIoo a b ∪ cIoo b a = {a, b}ᶜ := by
  ext x
  simp only [mem_union, mem_cIoo, mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
  constructor
  · rintro (h | h)
    · exact ⟨fun hx => sbtw_irrefl_left (hx ▸ h), fun hx => sbtw_irrefl_right (hx ▸ h)⟩
    · exact ⟨fun hx => sbtw_irrefl_right (hx ▸ h), fun hx => sbtw_irrefl_left (hx ▸ h)⟩
  · rintro ⟨hxa, hxb⟩
    rw [sbtw_iff_not_btw, sbtw_iff_not_btw, ← not_and_or]
    rintro ⟨h₁, h₂⟩
    rcases btw_antisymm h₁ h₂ with h | h | h
    · exact hxb h.symm
    · exact hxa h
    · exact hab h

end Set

namespace AddCircle

/-- Every point of the circle of length `1` is the image of a number of `[0, 1)`. -/
theorem exists_coe_eq (x : AddCircle (1 : ℝ)) :
    ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ (t : AddCircle (1 : ℝ)) = x := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
  refine ⟨Int.fract s, Int.fract_nonneg s, Int.fract_lt_one s, ?_⟩
  rw [← Int.self_sub_floor, AddCircle.coe_sub, sub_eq_self, ← zsmul_one,
    AddCircle.coe_zsmul, AddCircle.coe_period, zsmul_zero]

/-- Two numbers of `[0, 1)` with the same image on the circle of length `1` are equal. -/
theorem coe_injOn_Ico : InjOn ((↑) : ℝ → AddCircle (1 : ℝ)) (Ico 0 1) := fun s hs t ht h =>
  (coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0) (by simpa using hs) (by simpa using ht)).1 h

/-- The two open arcs between the images of `a < b` of `[0, 1)` on the circle of length `1`. -/
theorem mem_cIoo_coe_iff_of_lt {a b t : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b < 1) (ht : 0 ≤ t)
    (ht' : t < 1) :
    ((t : AddCircle (1 : ℝ)) ∈ cIoo (a : AddCircle (1 : ℝ)) b ↔ a < t ∧ t < b) ∧
      ((t : AddCircle (1 : ℝ)) ∈ cIoo (b : AddCircle (1 : ℝ)) a ↔ t < a ∨ b < t) := by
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
  rw [mem_cIoo, mem_cIoo, sbtw_iff_not_btw, sbtw_iff_not_btw, h₁, h₂, hbt, hba, hat, hab']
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

/-- The open arc between the images of two distinct numbers `a` and `b` of `[0, 1)`, for the image of
a number of `[0, 1)`. -/
theorem mem_cIoo_coe_iff_of_mem_Ico {a b t : ℝ} (ha : a ∈ Ico (0 : ℝ) 1) (hb : b ∈ Ico (0 : ℝ) 1)
    (hab : a ≠ b) (ht : t ∈ Ico (0 : ℝ) 1) :
    (t : AddCircle (1 : ℝ)) ∈ cIoo (a : AddCircle (1 : ℝ)) b ↔
      (a < b ∧ a < t ∧ t < b) ∨ (b < a ∧ (t < b ∨ a < t)) := by
  rcases hab.lt_or_gt with h | h
  · rw [(mem_cIoo_coe_iff_of_lt ha.1 h hb.2 ht.1 ht.2).1]
    exact ⟨fun h' => Or.inl ⟨h, h'⟩, fun h' => h'.elim And.right fun h'' => absurd h''.1 h.not_gt⟩
  · rw [(mem_cIoo_coe_iff_of_lt hb.1 h ha.2 ht.1 ht.2).2]
    exact ⟨fun h' => Or.inr ⟨h, h'⟩, fun h' => h'.elim (fun h'' => absurd h''.1 h.not_gt) And.right⟩

/-- The open arc between two distinct points of the circle of length `1` is the image of an open
interval. -/
theorem exists_cIoo_eq_image {a b : AddCircle (1 : ℝ)} (hab : a ≠ b) :
    ∃ x y : ℝ, x < y ∧ cIoo a b = ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ioo x y := by
  obtain ⟨α, hα0, hα1, rfl⟩ := exists_coe_eq a
  obtain ⟨β, hβ0, hβ1, rfl⟩ := exists_coe_eq b
  have hαβ : α ≠ β := fun h => hab (h ▸ rfl)
  rcases hαβ.lt_or_gt with h | h
  · refine ⟨α, β, h, Subset.antisymm ?_ ?_⟩
    · intro z hz
      obtain ⟨t, ht0, ht1, rfl⟩ := exists_coe_eq z
      exact ⟨t, (mem_cIoo_coe_iff_of_lt hα0 h hβ1 ht0 ht1).1.1 hz, rfl⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact (mem_cIoo_coe_iff_of_lt hα0 h hβ1 (hα0.trans ht.1.le) (ht.2.trans hβ1)).1.2 ht
  · -- The arc from `α` to `β < α` passes `0`.
    refine ⟨α, β + 1, by linarith, Subset.antisymm ?_ ?_⟩
    · intro z hz
      obtain ⟨t, ht0, ht1, rfl⟩ := exists_coe_eq z
      rcases (mem_cIoo_coe_iff_of_lt hβ0 h hα1 ht0 ht1).2.1 hz with ht | ht
      · exact ⟨t + 1, ⟨by linarith, by linarith⟩, AddCircle.coe_add_period 1 t⟩
      · exact ⟨t, ⟨ht, by linarith⟩, rfl⟩
    · rintro _ ⟨s, hs, rfl⟩
      by_cases hs1 : s < 1
      · exact (mem_cIoo_coe_iff_of_lt hβ0 h hα1 (hα0.trans hs.1.le) hs1).2.2 (Or.inr hs.1)
      · have hs' : ((s - 1 : ℝ) : AddCircle (1 : ℝ)) = s := by
          rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
        rw [← hs']
        have hs1' := not_lt.1 hs1
        exact (mem_cIoo_coe_iff_of_lt hβ0 h hα1 (by linarith) (by linarith [hs.2])).2.2
          (Or.inl (by linarith [hs.2]))

theorem isOpen_cIoo (a b : AddCircle (1 : ℝ)) : IsOpen (cIoo a b) := by
  by_cases hab : a = b
  · subst hab
    convert isOpen_empty
    exact eq_empty_of_forall_notMem fun _ h => sbtw_irrefl_left_right (mem_cIoo.1 h)
  · obtain ⟨x, y, -, h⟩ := exists_cIoo_eq_image hab
    rw [h]
    exact QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo

theorem isConnected_cIoo {a b : AddCircle (1 : ℝ)} (hab : a ≠ b) : IsConnected (cIoo a b) := by
  obtain ⟨x, y, hxy, h⟩ := exists_cIoo_eq_image hab
  rw [h]
  exact (isConnected_Ioo hxy).image _ (AddCircle.continuous_mk' 1).continuousOn

end AddCircle
