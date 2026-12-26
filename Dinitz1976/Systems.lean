module

public import Dinitz1976.Number

/-! # Footnote 3: systems of partitions with the crossing property

The structural graph of a system of partitions of a set into two parts. The proof is that of the theorem on
cycle without the weights: the four corners of two transversal partitions are refined to a cyclic
partition whose classes no partition of the system crosses.

The footnote speaks of a system for which the theorem on crossing minimum cuts is true. `IsCrossingSystem` reads
this with the theorem in its corrected form (`crossing`), not as it is printed. -/

@[expose] public section

namespace Dinitz1976

universe u

variable {V : Type u}

/-- A system of partitions of `V` into two nonempty sets, given by the sides of its partitions, that has
the property of the theorem on crossing minimum cuts in its corrected form (`crossing`): when `X ∩ Y` and
`Xᶜ ∩ Yᶜ` are nonempty, `X ∩ Y` is a side of a partition of the system. The printed theorem assumes only that
`X ∩ Y` is nonempty, and concludes for the pair `(X ∪ Y, Xᶜ ∪ Yᶜ)`, a partition only when `X = Y`. -/
structure IsCrossingSystem (𝓕 : Set (Set V)) : Prop where
  compl_mem : ∀ X ∈ 𝓕, Xᶜ ∈ 𝓕
  nonempty : ∀ X ∈ 𝓕, X.Nonempty
  inter_mem : ∀ X ∈ 𝓕, ∀ Y ∈ 𝓕, (X ∩ Y).Nonempty → (Xᶜ ∩ Yᶜ).Nonempty → X ∩ Y ∈ 𝓕

/-- A plant `Γ` and a map `φ` to its vertices represent the system `𝓕`, as in (a) and (b) of the main
result. -/
def Represents {W : Type u} (Γ : SimpleGraph W) (φ : V → W) (𝓕 : Set (Set V)) : Prop :=
  IsPlant Γ ∧ (∀ v₁ v₂, φ v₁ = φ v₂ ↔ ∀ X ∈ 𝓕, v₁ ∈ X ↔ v₂ ∈ X) ∧
    pullCut φ '' (cPlant Γ 1).properCuts = {R | ∃ X ∈ 𝓕, R = s(X, Xᶜ)}

variable {𝓕 : Set (Set V)}

/-! ### The neighbor of a class that is split -/

theorem IsCrossingSystem.compl_mem_iff (h : IsCrossingSystem 𝓕) {X : Set V} : Xᶜ ∈ 𝓕 ↔ X ∈ 𝓕 :=
  ⟨fun hX => by simpa using h.compl_mem _ hX, h.compl_mem X⟩

theorem IsCrossingSystem.union_mem (h : IsCrossingSystem 𝓕) {X Y : Set V} (hX : X ∈ 𝓕) (hY : Y ∈ 𝓕)
    (h₁ : (X ∩ Y).Nonempty) (h₂ : (Xᶜ ∩ Yᶜ).Nonempty) : X ∪ Y ∈ 𝓕 := by
  rw [← h.compl_mem_iff, Set.compl_union]
  exact h.inter_mem _ (h.compl_mem X hX) _ (h.compl_mem Y hY) h₂ (by simpa only [compl_compl] using h₁)

/-- When a partition crosses the class `A`, one of the two parts of `A` forms a side of the system with the
neighboring class `B`. -/
theorem IsCrossingSystem.exists_part_union (h : IsCrossingSystem 𝓕) {A B R : Set V}
    (hB : B ∈ 𝓕) (hAB : A ∪ B ∈ 𝓕) (hd : Disjoint A B) (hR : R ∈ 𝓕) (hAR : Transversal A R) :
    ∃ S ∈ 𝓕, Transversal A S ∧ (A ∩ S) ∪ B ∈ 𝓕 := by
  -- It is enough that `S` meets `B` and that `Sᶜ` meets the rest.
  have key : ∀ S ∈ 𝓕, Transversal A S → (S ∩ B).Nonempty → (Sᶜ ∩ (A ∪ B)ᶜ).Nonempty →
      (A ∩ S) ∪ B ∈ 𝓕 := by
    intro S hS hAS h₁ h₂
    have h₃ : S ∩ (A ∪ B) ∈ 𝓕 :=
      h.inter_mem S hS _ hAB (h₁.mono (Set.inter_subset_inter_right _ Set.subset_union_right)) h₂
    have h₄ : S ∩ (A ∪ B) ∪ B = (A ∩ S) ∪ B := by
      ext v
      simp only [Set.mem_union, Set.mem_inter_iff]
      tauto
    rw [← h₄]
    refine h.union_mem h₃ hB ?_ ?_
    · obtain ⟨v, hv, hvB⟩ := h₁
      exact ⟨v, ⟨hv, Or.inr hvB⟩, hvB⟩
    · obtain ⟨v, hvA, hvS⟩ := hAS.2.1
      exact ⟨v, fun hv => hvS hv.1, Set.disjoint_left.1 hd hvA⟩
  have hAR' : Transversal A Rᶜ := transversal_compl_right.2 hAR
  by_cases h₁ : (R ∩ B).Nonempty ∧ (Rᶜ ∩ (A ∪ B)ᶜ).Nonempty
  · exact ⟨R, hR, hAR, key R hR hAR h₁.1 h₁.2⟩
  · refine ⟨Rᶜ, h.compl_mem R hR, hAR', key _ (h.compl_mem R hR) hAR' ?_ ?_⟩
    all_goals
      obtain ⟨a, haA, haR⟩ := hAR.2.2.1
      obtain ⟨b, hbA, hbR⟩ := hAR.2.2.2
      obtain ⟨c, hc⟩ := h.nonempty _ (h.compl_mem _ hAB)
      obtain ⟨d, hd⟩ := h.nonempty _ hB
      by_contra hcon
      rw [Set.not_nonempty_iff_eq_empty] at hcon
      have hcon : ∀ v, _ := fun v => Set.eq_empty_iff_forall_notMem.1 hcon v
      refine h₁ ?_
    · have hBR : ∀ v ∈ B, v ∈ R := fun v hv => by
        by_contra hvR
        exact hcon v ⟨hvR, hv⟩
      exact ⟨⟨d, hBR d hd, hd⟩, ⟨b, hbR, fun hb => hb.elim hbA fun hb => hbR (hBR b hb)⟩⟩
    · have hcR : ∀ v, v ∉ A ∪ B → v ∉ R := fun v hv hvR => hcon v ⟨by rwa [compl_compl], hv⟩
      refine ⟨⟨a, haR, ?_⟩, ⟨c, hcR c hc, hc⟩⟩
      by_contra haB
      exact hcR a (fun h => h.elim haA haB) haR

/-! ### Cyclic partitions -/

/-- The classes `{v | f v = i}`, for `i < m`, are at least three and in a cyclic order in which the union of
the classes of any arc is a side of the system `𝓕`. The arcs that contain the class of `0` are the
complements of the others. -/
structure IsCyclicFamily (𝓕 : Set (Set V)) (m : ℕ) (f : V → ℕ) : Prop where
  three_le : 3 ≤ m
  lt : ∀ v, f v < m
  surj : ∀ i < m, ∃ v, f v = i
  arc_mem : ∀ i j, i < j → j < m → {v | i < f v ∧ f v ≤ j} ∈ 𝓕

namespace IsCyclicFamily

variable {m : ℕ} {f : V → ℕ}

theorem class_mem (hF : IsCrossingSystem 𝓕) (h : IsCyclicFamily 𝓕 m f) {i : ℕ} (hi : i < m) :
    {v | f v = i} ∈ 𝓕 := by
  have h3 := h.three_le
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · rw [← hF.compl_mem_iff]
    convert h.arc_mem 0 (m - 1) (by omega) (by omega) using 1
    ext v
    have := h.lt v
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
    omega
  · convert h.arc_mem (i - 1) i (by omega) hi using 1
    ext v
    simp only [Set.mem_ofPred_eq]
    omega

/-- Two consecutive classes form a side. -/
theorem pair_mem (hF : IsCrossingSystem 𝓕) (h : IsCyclicFamily 𝓕 m f) {i : ℕ} (hi : i + 1 < m) :
    {v | f v = i ∨ f v = i + 1} ∈ 𝓕 := by
  have h3 := h.three_le
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · rw [← hF.compl_mem_iff]
    convert h.arc_mem 1 (m - 1) (by omega) (by omega) using 1
    ext v
    have := h.lt v
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
    omega
  · convert h.arc_mem (i - 1) (i + 1) (by omega) hi using 1
    ext v
    simp only [Set.mem_ofPred_eq]
    omega

/-- The order can start from any class. -/
theorem rotate (hF : IsCrossingSystem 𝓕) (h : IsCyclicFamily 𝓕 m f) {i : ℕ} (hi : i < m) :
    IsCyclicFamily 𝓕 m fun v => if i ≤ f v then f v - i else f v + m - i := by
  refine ⟨h.three_le, fun v => ?_, fun j hj => ?_, fun a b hab hb => ?_⟩
  · have := h.lt v
    split_ifs <;> omega
  · by_cases hij : i + j < m
    · obtain ⟨v, hv⟩ := h.surj (i + j) hij
      exact ⟨v, by split_ifs <;> omega⟩
    · obtain ⟨v, hv⟩ := h.surj (i + j - m) (by omega)
      exact ⟨v, by split_ifs <;> omega⟩
  · by_cases h₁ : b + i < m
    · convert h.arc_mem (a + i) (b + i) (by omega) h₁ using 1
      ext v
      have := h.lt v
      simp only [Set.mem_ofPred_eq]
      split_ifs <;> omega
    · by_cases h₂ : a + i < m
      · rw [← hF.compl_mem_iff]
        convert h.arc_mem (b + i - m) (a + i) (by omega) h₂ using 1
        ext v
        have := h.lt v
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
        split_ifs <;> omega
      · convert h.arc_mem (a + i - m) (b + i - m) (by omega) (by omega) using 1
        ext v
        have := h.lt v
        simp only [Set.mem_ofPred_eq]
        split_ifs <;> omega

open Classical in
/-- The class of `0` is split in two, in the order given by the part that forms a side with the next
class. -/
theorem split (hF : IsCrossingSystem 𝓕) (h : IsCyclicFamily 𝓕 m f) {S : Set V} (hS : S ∈ 𝓕)
    (hAS : Transversal {v | f v = 0} S) (hSB : ({v | f v = 0} ∩ S) ∪ {v | f v = 1} ∈ 𝓕) :
    IsCyclicFamily 𝓕 (m + 1) fun v => if f v = 0 then (if v ∈ S then 1 else 0) else f v + 1 := by
  have h3 := h.three_le
  obtain ⟨a, ha, haS⟩ := hAS.1
  obtain ⟨b, hb, hbS⟩ := hAS.2.1
  have ha : f a = 0 := ha
  have hb : f b = 0 := hb
  have hbS : b ∉ S := hbS
  refine ⟨by omega, fun v => ?_, fun j hj => ?_, fun i j hij hj => ?_⟩
  · have := h.lt v
    split_ifs <;> omega
  · match j with
    | 0 => exact ⟨b, by simp only [hb, hbS, ite_true, ite_false]⟩
    | 1 => exact ⟨a, by simp only [ha, haS, ite_true]⟩
    | j + 2 =>
      obtain ⟨v, hv⟩ := h.surj (j + 1) (by omega)
      exact ⟨v, by simp only [hv, Nat.succ_ne_zero, ite_false]⟩
  · rcases Nat.eq_zero_or_pos i with rfl | hi
    · by_cases hj1 : j = 1
      · convert hF.inter_mem _ (h.class_mem hF (by omega : 0 < m)) S hS hAS.1 hAS.2.2.2 using 1
        ext v
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, hj1]
        split_ifs with h₁ h₂ <;> simp [h₁] <;> exact h₂
      · obtain ⟨c, hc⟩ := h.surj 1 (by omega)
        convert hF.union_mem hSB (h.arc_mem 0 (j - 1) (by omega) (by omega))
          ⟨c, Or.inr hc, by rw [Set.mem_ofPred_eq, hc]; omega⟩
          ⟨b, fun h' => h'.elim (fun h' => hbS h'.2) fun h' => by
            rw [Set.mem_ofPred_eq, hb] at h'; omega, fun h' => by
            rw [Set.mem_ofPred_eq, hb] at h'; omega⟩ using 1
        ext v
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union]
        by_cases h₁ : f v = 0
        · by_cases h₂ : v ∈ S
          · simp only [h₁, h₂, ite_true, and_self, true_or, iff_true]
            omega
          · simp [h₁, h₂]
        · simp only [h₁, ite_false, false_and, false_or]
          omega
    · convert h.arc_mem (i - 1) (j - 1) (by omega) (by omega) using 1
      ext v
      simp only [Set.mem_ofPred_eq]
      split_ifs <;> omega

theorem le_card [Finite V] (h : IsCyclicFamily 𝓕 m f) : m ≤ Nat.card V := by
  have : Function.Surjective fun v => (⟨f v, h.lt v⟩ : Fin m) := fun i => by
    obtain ⟨v, hv⟩ := h.surj i i.isLt
    exact ⟨v, Fin.ext hv⟩
  simpa using Nat.card_le_card_of_surjective _ this

/-- The order can start from the class of `i`. -/
theorem exists_rotate (hF : IsCrossingSystem 𝓕) (h : IsCyclicFamily 𝓕 m f) {i : ℕ} (hi : i < m) :
    ∃ g : V → ℕ, IsCyclicFamily 𝓕 m g ∧ (∀ v w, g v = g w → f v = f w) ∧
      {v | g v = 0} = {v | f v = i} := by
  refine ⟨_, h.rotate hF hi, fun v w hvw => ?_, ?_⟩
  · have := h.lt v
    have := h.lt w
    split_ifs at hvw <;> omega
  · ext v
    have := h.lt v
    simp only [Set.mem_ofPred_eq]
    split_ifs <;> omega

/-- A class that a partition of the system crosses can be split. -/
theorem exists_split (hF : IsCrossingSystem 𝓕) (h : IsCyclicFamily 𝓕 m f) {R : Set V} (hR : R ∈ 𝓕)
    (hAR : Transversal {v | f v = 0} R) :
    ∃ g : V → ℕ, IsCyclicFamily 𝓕 (m + 1) g ∧ ∀ v w, g v = g w → f v = f w := by
  have h3 := h.three_le
  have hAB : {v | f v = 0} ∪ {v | f v = 1} ∈ 𝓕 := h.pair_mem hF (by omega : 0 + 1 < m)
  have hd : Disjoint {v | f v = 0} {v | f v = 1} := Set.disjoint_left.2 fun v hv hv' => by
    rw [Set.mem_ofPred_eq] at hv hv'
    omega
  obtain ⟨S, hS, hAS, hSB⟩ := hF.exists_part_union (h.class_mem hF (by omega)) hAB hd hR hAR
  refine ⟨_, h.split hF hS hAS hSB, fun v w hvw => ?_⟩
  split_ifs at hvw <;> omega

/-- **A cyclic partition can be refined until no partition of the system crosses its classes.** -/
theorem exists_refinement [Finite V] (hF : IsCrossingSystem 𝓕) (h : IsCyclicFamily 𝓕 m f) :
    ∃ m' f', IsCyclicFamily 𝓕 m' f' ∧ (∀ v w, f' v = f' w → f v = f w) ∧
      ∀ i < m', ∀ Y ∈ 𝓕, ¬ Transversal {v | f' v = i} Y := by
  induction hn : Nat.card V - m using Nat.strong_induction_on generalizing m f with
  | ind n ih =>
    by_cases hcon : ∀ i < m, ∀ Y ∈ 𝓕, ¬ Transversal {v | f v = i} Y
    · exact ⟨m, f, h, fun _ _ h => h, hcon⟩
    · push Not at hcon
      obtain ⟨i, hi, R, hR, hiR⟩ := hcon
      obtain ⟨g, hg, hgf, hg0⟩ := h.exists_rotate hF hi
      obtain ⟨g', hg', hgg'⟩ := hg.exists_split hF hR (hg0 ▸ hiR)
      have := hg'.le_card
      obtain ⟨m', f', hf', hff', hunc⟩ := ih _ (by omega) hg' rfl
      exact ⟨m', f', hf', fun v w hvw => hgf v w (hgg' v w (hff' v w hvw)), hunc⟩

/-- **A partition of the system that parts no class is given by an arc**, when for transversal partitions
of the system the opposite parts never form a partition of the system. -/
theorem exists_arc [Finite V] (hF : IsCrossingSystem 𝓕)
    (hdiag : ∀ X ∈ 𝓕, ∀ Y ∈ 𝓕, Transversal X Y → (X ∩ Y) ∪ (Xᶜ ∩ Yᶜ) ∉ 𝓕)
    (h : IsCyclicFamily 𝓕 m f) {P : Set V} (hP : P ∈ 𝓕) (hPf : ∀ v w, f v = f w → v ∈ P → w ∈ P) :
    ∃ i j, i < j ∧ j < m ∧
      (P = {v | i < f v ∧ f v ≤ j} ∨ P = {v | i < f v ∧ f v ≤ j}ᶜ) := by
  have h3 := h.three_le
  obtain ⟨z, hz⟩ := h.surj 0 (by omega)
  wlog hzP : z ∉ P generalizing P
  · rw [not_not] at hzP
    obtain ⟨i, j, hij, hj, h'⟩ := this (hF.compl_mem P hP)
      (fun v w hvw hv hw => hv (hPf w v hvw.symm hw)) (fun h' => h' hzP)
    refine ⟨i, j, hij, hj, h'.symm.imp (fun h' => ?_) (fun h' => ?_)⟩
    · exact compl_injective h'
    · rw [← h', compl_compl]
  have hpos : ∀ v ∈ P, 0 < f v := fun v hv => by
    by_contra h0
    exact hzP (hPf v z (by omega) hv)
  obtain ⟨a, ha, hamin⟩ := Set.exists_min_image P f (Set.toFinite _) (hF.nonempty P hP)
  obtain ⟨b, hb, hbmax⟩ := Set.exists_max_image P f (Set.toFinite _) (hF.nonempty P hP)
  by_cases hconv : ∀ v, f a ≤ f v → f v ≤ f b → v ∈ P
  · have ha0 := hpos a ha
    have hab := hamin b hb
    refine ⟨f a - 1, f b, by omega, h.lt b, Or.inl ?_⟩
    ext v
    constructor
    · intro hv
      have h₁ := hamin v hv
      have h₂ := hbmax v hv
      rw [Set.mem_ofPred_eq]
      omega
    · rintro ⟨h₁, h₂⟩
      exact hconv v (by omega) h₂
  · -- Take a class outside `P` between two of its classes, and the classes of `P` nearest to it.
    exfalso
    push Not at hconv
    obtain ⟨v, hav, hvb, hv⟩ := hconv
    have hne : ∀ w ∈ P, f w ≠ f v := fun w hw he => hv (hPf w v he hw)
    obtain ⟨u, ⟨hu, huv⟩, humax⟩ := Set.exists_max_image {x ∈ P | f x < f v} f (Set.toFinite _)
      ⟨a, ha, lt_of_le_of_ne hav (hne a ha)⟩
    obtain ⟨c, ⟨hc, hvc⟩, hcmin⟩ := Set.exists_min_image {x ∈ P | f v < f x} f (Set.toFinite _)
      ⟨b, hb, lt_of_le_of_ne hvb (hne b hb).symm⟩
    have hu0 := hpos u hu
    have hcm := h.lt c
    refine hdiag _ (h.arc_mem (f u - 1) (f c - 1) (by omega) (by omega)) _
      (h.arc_mem (f u) (f c) (by omega) hcm) ⟨⟨v, ?_⟩, ⟨u, ?_⟩, ⟨c, ?_⟩, ⟨z, ?_⟩⟩ ?_
    any_goals
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_compl_iff]
      omega
    rw [← hF.compl_mem_iff]
    convert hF.inter_mem P hP _ (h.arc_mem (f u - 1) (f c) (by omega) hcm)
      ⟨u, hu, by rw [Set.mem_ofPred_eq]; omega⟩
      ⟨z, hzP, by rw [Set.mem_compl_iff, Set.mem_ofPred_eq]; omega⟩ using 1
    ext w
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_union]
    constructor
    · intro hw
      have hw' : f w = f u ∨ f w = f c := by omega
      refine ⟨hw'.elim (fun he => hPf u w he.symm hu) (fun he => hPf c w he.symm hc), by omega⟩
    · rintro ⟨hwP, hw⟩
      have h₁ := hne w hwP
      have h₂ : f w < f v → f w ≤ f u := fun hlt => humax w ⟨hwP, hlt⟩
      have h₃ : f v < f w → f c ≤ f w := fun hlt => hcmin w ⟨hwP, hlt⟩
      omega

end IsCyclicFamily

/-! ### The partitions that no partition of the system crosses -/

/-- The sides of the partitions of the system that are parallel to all its partitions: the analogue of the
p-cuts. -/
def uncrossed (𝓕 : Set (Set V)) : Set (Set V) := {X ∈ 𝓕 | ∀ Y ∈ 𝓕, ¬ Transversal X Y}

theorem IsCrossingSystem.isParallelSystem [Finite V] (hF : IsCrossingSystem 𝓕) :
    IsParallelSystem (uncrossed 𝓕) :=
  ⟨Set.toFinite _,
    fun X hX => ⟨hF.compl_mem X hX.1, fun Y hY h => hX.2 Y hY (transversal_compl_left.1 h)⟩,
    fun X hX => hF.nonempty X hX.1, fun _ hX Y hY => hX.2 Y hY.1⟩

/-- **The classes of a cyclic partition that no partition of the system crosses form a bundle.** -/
theorem IsCyclicFamily.isBundle [Finite V] (hF : IsCrossingSystem 𝓕) {m : ℕ} {f : V → ℕ}
    (h : IsCyclicFamily 𝓕 m f) (hunc : ∀ i < m, ∀ Y ∈ 𝓕, ¬ Transversal {v | f v = i} Y) :
    IsBundle (uncrossed 𝓕) {X | ∃ i < m, X = {v | f v = i}} := by
  have h3 := h.three_le
  have h𝓛 := hF.isParallelSystem
  have hclass : ∀ i < m, {v | f v = i} ∈ uncrossed 𝓕 := fun i hi => ⟨h.class_mem hF hi, hunc i hi⟩
  -- When `W` and its complement are in no class, `W` contains with a class the next one.
  have key : ∀ W ∈ uncrossed 𝓕, (∀ i < m, ¬ W ⊆ {v | f v = i}) → (∀ i < m, ¬ Wᶜ ⊆ {v | f v = i}) →
      ∀ v ∈ W, f v ≠ 0 := by
    intro W hW h₁ h₂ v₀ hv₀ hfv₀
    have hpart : ∀ i < m, {v | f v = i} ⊆ W ∨ {v | f v = i} ⊆ Wᶜ := by
      intro i hi
      by_contra hcon
      rw [not_or, Set.not_subset, Set.not_subset] at hcon
      obtain ⟨⟨a, ha, haW⟩, b, hb, hbW⟩ := hcon
      obtain ⟨c, hc, hci⟩ := Set.not_subset.1 (h₁ i hi)
      obtain ⟨d, hd, hdi⟩ := Set.not_subset.1 (h₂ i hi)
      exact hunc i hi W hW.1 ⟨⟨b, hb, not_not.1 hbW⟩, ⟨a, ha, haW⟩, ⟨c, hci, hc⟩, ⟨d, hdi, hd⟩⟩
    have hall : ∀ i < m, {v | f v = i} ⊆ W := by
      intro i
      induction i with
      | zero =>
        intro hi
        exact (hpart 0 hi).resolve_right fun h' => h' hfv₀ hv₀
      | succ i ih =>
        intro hi
        refine (hpart (i + 1) hi).resolve_right fun h' => ?_
        have hiW := ih (by omega)
        obtain ⟨a, ha⟩ := h.surj i (by omega)
        obtain ⟨b, hb⟩ := h.surj (i + 1) hi
        obtain ⟨c, hc, hci⟩ := Set.not_subset.1 (h₁ i (by omega))
        obtain ⟨d, hd, hdi⟩ := Set.not_subset.1 (h₂ (i + 1) hi)
        exact hW.2 _ (h.pair_mem hF hi) ⟨⟨a, hiW ha, Or.inl ha⟩,
          ⟨c, hc, fun hc' => hc'.elim hci fun hc' => h' hc' hc⟩, ⟨b, h' hb, Or.inr hb⟩,
          ⟨d, hd, fun hd' => hd'.elim (fun hd' => hd (hiW hd')) hdi⟩⟩
    obtain ⟨w, hw⟩ := h𝓛.compl_nonempty hW
    exact hw (hall (f w) (h.lt w) rfl)
  have hO : IsOrientation (uncrossed 𝓕) {Y ∈ uncrossed 𝓕 | ∃ i < m, Y ⊆ {v | f v = i}} := by
    refine ⟨fun Y hY => hY.1, fun X hX => ⟨?_, fun hXO => ?_⟩,
      fun X hX Y hY hYX => ⟨hY, hX.2.imp fun i hi => ⟨hi.1, hYX.trans hi.2⟩⟩⟩
    · rintro ⟨-, i, hi, h₁⟩ ⟨-, j, hj, h₂⟩
      obtain ⟨l, hl, hli, hlj⟩ : ∃ l < m, l ≠ i ∧ l ≠ j := by
        by_contra hcon
        push Not at hcon
        have := hcon 0
        have := hcon 1
        have := hcon 2
        omega
      obtain ⟨v, hv⟩ := h.surj l hl
      by_cases hvX : v ∈ X
      · exact hlj (hv.symm.trans (h₂ hvX))
      · exact hli (hv.symm.trans (h₁ hvX))
    · by_contra hXO'
      have h₁ : ∀ i < m, ¬ X ⊆ {v | f v = i} := fun i hi h' => hXO ⟨hX, i, hi, h'⟩
      have h₂ : ∀ i < m, ¬ Xᶜ ⊆ {v | f v = i} := fun i hi h' =>
        hXO' ⟨h𝓛.compl_mem X hX, i, hi, h'⟩
      obtain ⟨z, hz⟩ := h.surj 0 (by omega)
      by_cases hzX : z ∈ X
      · exact key X hX h₁ h₂ z hzX hz
      · exact key Xᶜ (h𝓛.compl_mem X hX) h₂ (by simpa only [compl_compl] using h₁) z hzX hz
  refine h𝓛.isBundle_iff.2 ⟨_, hO, ?_⟩
  ext X
  constructor
  · intro hX
    obtain ⟨hX𝓛, i, hi, hXi⟩ := hX.prop
    exact ⟨i, hi, hXi.antisymm (hX.le_of_ge ⟨hclass i hi, i, hi, subset_rfl⟩ hXi)⟩
  · rintro ⟨i, hi, rfl⟩
    refine ⟨⟨hclass i hi, i, hi, subset_rfl⟩, ?_⟩
    rintro Y ⟨-, j, hj, hYj⟩ hiY
    obtain ⟨v, hv⟩ := h.surj i hi
    have hij : i = j := hv.symm.trans (hYj (hiY hv))
    exact hij ▸ hYj

open Classical in
/-- The four corners of two transversal partitions, in cyclic order. -/
theorem IsCrossingSystem.isCyclicFamily (hF : IsCrossingSystem 𝓕) {X Y : Set V} (hX : X ∈ 𝓕)
    (hY : Y ∈ 𝓕) (hXY : Transversal X Y) :
    IsCyclicFamily 𝓕 4 fun v => if v ∈ X then (if v ∈ Y then 0 else 1) else (if v ∈ Y then 3 else 2) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := id hXY
  have hXc := hF.compl_mem X hX
  have hYc := hF.compl_mem Y hY
  refine ⟨by omega, fun v => ?_, fun i hi => ?_, fun i j hij hj => ?_⟩
  · split_ifs <;> omega
  · obtain ⟨a, ha, ha'⟩ := h₁
    obtain ⟨b, hb, hb'⟩ := h₂
    obtain ⟨c, hc, hc'⟩ := h₃
    obtain ⟨d, hd, hd'⟩ := h₄
    rw [Set.mem_compl_iff] at hb' hc hd hd'
    match i, hi with
    | 0, _ => exact ⟨a, by simp only [ha, ha', ite_true]⟩
    | 1, _ => exact ⟨b, by simp only [hb, hb', ite_true, ite_false]⟩
    | 2, _ => exact ⟨d, by simp only [hd, hd', ite_false]⟩
    | 3, _ => exact ⟨c, by simp only [hc, hc', ite_true, ite_false]⟩
  · have e₁ := hF.inter_mem X hX Yᶜ hYc h₂ (by rwa [compl_compl])
    have e₂ := hF.inter_mem Xᶜ hXc Yᶜ hYc h₄ (by rwa [compl_compl, compl_compl])
    have e₃ := hF.inter_mem Xᶜ hXc Y hY h₃ (by rwa [compl_compl])
    have e₄ := hF.compl_mem _ (hF.inter_mem X hX Y hY h₁ h₄)
    have : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨
      (i = 2 ∧ j = 3) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · convert e₁ using 1
      ext v
      by_cases hvX : v ∈ X <;> by_cases hvY : v ∈ Y <;> simp [hvX, hvY]
    · convert hYc using 1
      ext v
      by_cases hvX : v ∈ X <;> by_cases hvY : v ∈ Y <;> simp [hvX, hvY]
    · convert e₄ using 1
      ext v
      by_cases hvX : v ∈ X <;> by_cases hvY : v ∈ Y <;> simp [hvX, hvY]
    · convert e₂ using 1
      ext v
      by_cases hvX : v ∈ X <;> by_cases hvY : v ∈ Y <;> simp [hvX, hvY]
    · convert hXc using 1
      ext v
      by_cases hvX : v ∈ X <;> by_cases hvY : v ∈ Y <;> simp [hvX, hvY]
    · convert e₃ using 1
      ext v
      by_cases hvX : v ∈ X <;> by_cases hvY : v ∈ Y <;> simp [hvX, hvY]

variable [Finite V]

/-- **The theorem on cycle for a system of partitions.** When the partition `(Z, Zᶜ)` of the system is
crossed, the bundle of the uncrossed partitions that neighbor it has a cyclic order in which the partitions
of the system that part no side of the bundle are those of the arcs. -/
theorem IsCrossingSystem.exists_cyclic_order (hF : IsCrossingSystem 𝓕)
    (hdiag : ∀ X ∈ 𝓕, ∀ Y ∈ 𝓕, Transversal X Y → (X ∩ Y) ∪ (Xᶜ ∩ Yᶜ) ∉ 𝓕) {Z : Set V} (hZ : Z ∈ 𝓕)
    (hZ' : Z ∉ uncrossed 𝓕) :
    ∃ (k : ℕ) (x : Fin (k + 3) → Set V), Function.Injective x ∧
      Set.range x = neighborsOf (uncrossed 𝓕) Z ∧ (∀ v, ∃ i, v ∈ x i) ∧
      (∀ i j, i < j → {v | ∃ l, i < l ∧ l ≤ j ∧ v ∈ x l} ∈ 𝓕) ∧
      ∀ P ∈ 𝓕, Saturated (neighborsOf (uncrossed 𝓕) Z) P → ∃ i j, i < j ∧
        (P = {v | ∃ l, i < l ∧ l ≤ j ∧ v ∈ x l} ∨ P = {v | ∃ l, i < l ∧ l ≤ j ∧ v ∈ x l}ᶜ) := by
  classical
  have h𝓛 := hF.isParallelSystem
  obtain ⟨Y, hY, hZY⟩ : ∃ Y ∈ 𝓕, Transversal Z Y := by
    by_contra hcon
    push Not at hcon
    exact hZ' ⟨hZ, hcon⟩
  obtain ⟨m, f, hf, hfZ, hunc⟩ := (hF.isCyclicFamily hZ hY hZY).exists_refinement hF
  have hbundle := hf.isBundle hF hunc
  have hsat : Saturated {X | ∃ i < m, X = {v | f v = i}} Z := by
    rintro _ ⟨i, hi, rfl⟩
    by_contra hcon
    rw [not_or, Set.not_subset, Set.not_subset] at hcon
    obtain ⟨⟨a, ha, haZ⟩, b, hb, hbZ⟩ := hcon
    have := hfZ a b (Eq.trans ha (Eq.symm hb))
    rw [Set.mem_compl_iff, not_not] at hbZ
    simp only [haZ, hbZ, ite_true, ite_false] at this
    split_ifs at this <;> omega
  have hB := h𝓛.eq_neighborsOf (hF.nonempty Z hZ) (hF.nonempty _ (hF.compl_mem Z hZ)) hZ'
    (fun X hX h => hX.2 Z hZ h.symm) hbundle hsat
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by have := hf.three_le; omega⟩
  have harc : ∀ i j : Fin (k + 3), {v | ∃ l : Fin (k + 3), i < l ∧ l ≤ j ∧ f v = l} =
      {v | (i : ℕ) < f v ∧ f v ≤ j} := by
    intro i j
    ext v
    constructor
    · rintro ⟨l, h₁, h₂, h₃⟩
      rw [Set.mem_ofPred_eq, h₃]
      exact ⟨h₁, h₂⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨⟨f v, hf.lt v⟩, h₁, h₂, rfl⟩
  refine ⟨k, fun i => {v | f v = i}, fun i j hij => ?_, ?_, fun v => ⟨⟨f v, hf.lt v⟩, rfl⟩,
    fun i j hij => ?_, fun P hP hPs => ?_⟩
  · obtain ⟨v, hv⟩ := hf.surj i i.isLt
    exact Fin.ext (hv.symm.trans ((Set.ext_iff.1 hij v).1 hv))
  · rw [← hB]
    ext X
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, i.isLt, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
  · have := hf.arc_mem i j hij j.isLt
    rwa [← harc] at this
  · rw [← hB] at hPs
    obtain ⟨i, j, hij, hj, h⟩ := hf.exists_arc hF hdiag hP fun v w hvw hv => by
      rcases hPs _ ⟨f v, hf.lt v, rfl⟩ with h' | h'
      · exact h' hvw.symm
      · exact absurd hv (h' rfl)
    have he := harc ⟨i, hij.trans hj⟩ ⟨j, hj⟩
    exact ⟨⟨i, hij.trans hj⟩, ⟨j, hj⟩, hij, h.imp (fun h => h.trans he.symm)
      (fun h => h.trans (congr_arg compl he.symm))⟩

/-- **The structural graph of a system of partitions** (`fn3`), footnote 3, p. 297, in corrected form. A
system with the corrected crossing property in which, for transversal partitions `(X, Xᶜ)` and `(Y, Yᶜ)`, the
opposite parts never form a partition of the system, is represented by a plant. -/
theorem IsCrossingSystem.exists_plant {𝓕 : Set (Set V)} (h : IsCrossingSystem 𝓕)
    (hdiag : ∀ X ∈ 𝓕, ∀ Y ∈ 𝓕, Transversal X Y → (X ∩ Y) ∪ (Xᶜ ∩ Yᶜ) ∉ 𝓕) :
    ∃ (W : Type u) (_ : Finite W) (Γ : SimpleGraph W) (φ : V → W), Represents Γ φ 𝓕 := by
  have h𝓛 := h.isParallelSystem
  let Lab : Set (Set (Set V)) := {B | ∃ Z ∈ 𝓕, Z ∉ uncrossed 𝓕 ∧ B = neighborsOf (uncrossed 𝓕) Z}
  have hinternal : ∀ Z ∈ 𝓕, Z ∉ uncrossed 𝓕 → IsBundle (uncrossed 𝓕) (neighborsOf (uncrossed 𝓕) Z) :=
    fun Z hZ hZ' => (h𝓛.internal (h.nonempty Z hZ) (h.nonempty _ (h.compl_mem Z hZ)) hZ'
      fun X hX h => hX.2 Z hZ h.symm).1
  have hord : ∀ L : Lab, ∃ (k : ℕ) (x : Fin (k + 3) → Set V), Function.Injective x ∧
      Set.range x = L.1 ∧ (∀ v, ∃ i, v ∈ x i) ∧
      (∀ i j, i < j → {v | ∃ l, i < l ∧ l ≤ j ∧ v ∈ x l} ∈ 𝓕) ∧
      ∀ P ∈ 𝓕, Saturated L.1 P → ∃ i j, i < j ∧
        (P = {v | ∃ l, i < l ∧ l ≤ j ∧ v ∈ x l} ∨ P = {v | ∃ l, i < l ∧ l ≤ j ∧ v ∈ x l}ᶜ) := by
    rintro ⟨_, Z, hZ, hZ', rfl⟩
    exact h.exists_cyclic_order hdiag hZ hZ'
  choose k x hinj hrange hcov hmem hint using hord
  have hbundle : ∀ L : Lab, IsBundle (uncrossed 𝓕) L.1 := by
    rintro ⟨_, Z, hZ, hZ', rfl⟩
    exact hinternal Z hZ hZ'
  -- The consecutive sides of the labeled bundles.
  let cyc : Set V → Set V → Prop := fun X Y =>
    ∃ (L : Lab) (i j : Fin (k L + 3)), X = x L i ∧ Y = x L j ∧ (SimpleGraph.cycleGraph (k L + 3)).Adj i j
  let D : Labeling (uncrossed 𝓕) Lab cyc :=
    ⟨h𝓛, hbundle, k, x, hinj, hrange, fun L i j hij => by
      constructor
      · rintro ⟨L', i', j', hi, hj, hadj⟩
        have hL : L = L' := by
          have h₁ : x L i ∈ L.1 := hrange L ▸ ⟨i, rfl⟩
          have h₂ : x L i ∈ L'.1 := hrange L' ▸ ⟨i', hi.symm⟩
          exact Subtype.ext ((h𝓛.eq_branches_of_mem (hbundle L) h₁).2.trans
            (h𝓛.eq_branches_of_mem (hbundle L') h₂).2.symm)
        subst hL
        rwa [hinj L hi, hinj L hj]
      · exact fun hadj => ⟨L, i, j, rfl, rfl, hadj⟩⟩
  have harc : ∀ X ∈ 𝓕, X ∉ uncrossed 𝓕 → ∃ (L : Lab) (i j : Fin (k L + 3)), i < j ∧
      (X = D.arcUnion L i j ∨ X = (D.arcUnion L i j)ᶜ) := by
    intro X hX hX'
    obtain ⟨i, j, hij, h'⟩ := hint ⟨_, X, hX, hX', rfl⟩ X hX fun Y hY => hY.1
    exact ⟨_, i, j, hij, h'⟩
  refine ⟨StructuralVertex (uncrossed 𝓕) Lab, inferInstance, structuralGraph (uncrossed 𝓕) Lab cyc,
    D.phi hcov, D.isPlant, fun v₁ v₂ => (D.phi_eq_iff hcov).trans ⟨fun h' X hX => ?_, fun h' X hX =>
      h' X hX.1⟩, ?_⟩
  · by_cases hX' : X ∈ uncrossed 𝓕
    · exact h' X hX'
    · obtain ⟨L, i, j, -, hXij⟩ := harc X hX hX'
      have hl : ∀ l, v₁ ∈ x L l ↔ v₂ ∈ x L l := fun l =>
        h' _ (h𝓛.eq_branches_of_mem (hbundle L) (hrange L ▸ ⟨l, rfl⟩)).1
      have hiff : v₁ ∈ D.arcUnion L i j ↔ v₂ ∈ D.arcUnion L i j :=
        exists_congr fun l => and_congr_right fun _ => and_congr_right fun _ => hl l
      rcases hXij with rfl | rfl
      · exact hiff
      · exact not_congr hiff
  · rw [D.image_pullCut_phi hcov]
    ext R
    constructor
    · rintro (⟨X, hX, rfl⟩ | ⟨L, i, j, hij, rfl⟩)
      · exact ⟨X, hX.1, rfl⟩
      · exact ⟨_, hmem L i j hij, rfl⟩
    · rintro ⟨X, hX, rfl⟩
      by_cases hX' : X ∈ uncrossed 𝓕
      · exact Or.inl ⟨X, hX', rfl⟩
      · obtain ⟨L, i, j, hij, rfl | rfl⟩ := harc X hX hX'
        · exact Or.inr ⟨L, i, j, hij, rfl⟩
        · exact Or.inr ⟨L, i, j, hij, by rw [compl_compl, Sym2.eq_swap]⟩

/-- **The added condition is necessary** (`fn3-necessary`), p. 297: in a system that a plant represents, the
opposite parts of transversal partitions never form a partition of the system. -/
theorem Represents.opposite_notMem {W : Type u} [Finite W] {Γ : SimpleGraph W} {φ : V → W}
    (h : Represents Γ φ 𝓕) (hne : ∀ X ∈ 𝓕, X.Nonempty) (hcompl : ∀ X ∈ 𝓕, Xᶜ ∈ 𝓕) {X Y : Set V}
    (hX : X ∈ 𝓕) (hY : Y ∈ 𝓕) (hXY : Transversal X Y) : (X ∩ Y) ∪ (Xᶜ ∩ Yᶜ) ∉ 𝓕 := by
  intro hD
  obtain ⟨r, hr⟩ := exists_arc_order h.1 φ
  have harc : ∀ Z ∈ 𝓕, ∃ i j, i < j ∧ ((∀ v, v ∈ Z ↔ i < r v ∧ r v ≤ j) ∨
      ∀ v, v ∈ Z ↔ ¬ (i < r v ∧ r v ≤ j)) := by
    intro Z hZ
    have hmem : s(Z, Zᶜ) ∈ pullCut φ '' (cPlant Γ 1).properCuts := h.2.2 ▸ ⟨Z, hZ, rfl⟩
    obtain ⟨_, ⟨S, hS, rfl⟩, he⟩ := hmem
    rw [pullCut_mk] at he
    have hS' : φ ⁻¹' S = Z ∨ φ ⁻¹' S = Zᶜ := (Sym2.eq_iff.1 he).imp And.left And.left
    have hn₁ := hne Z hZ
    have hn₂ := hne _ (hcompl Z hZ)
    obtain ⟨i, j, hij, h'⟩ := hr 1 S hS (by rcases hS' with h' | h' <;> rwa [h'])
      (by rcases hS' with h' | h' <;> rw [h'] <;> simpa only [compl_compl])
    refine ⟨i, j, hij, ?_⟩
    rcases hS' with e | e <;> rw [e] at h' <;> rcases h' with h' | h'
    · exact Or.inl fun v => Set.ext_iff.1 h' v
    · exact Or.inr fun v => Set.ext_iff.1 h' v
    · exact Or.inr fun v => (not_iff_comm.1 (Set.ext_iff.1 h' v)).symm
    · exact Or.inl fun v => not_iff_not.1 (Set.ext_iff.1 h' v)
  -- Of the four corners in the cyclic order, one would be next to the three others.
  obtain ⟨⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩, ⟨c, hc, hc'⟩, ⟨d, hd, hd'⟩⟩ := hXY
  obtain ⟨i₁, j₁, h₁, hX'⟩ := harc X hX
  obtain ⟨i₂, j₂, h₂, hY'⟩ := harc Y hY
  obtain ⟨i₃, j₃, h₃, hD'⟩ := harc _ hD
  rw [Set.mem_compl_iff] at hb' hc hd hd'
  have hDa : a ∈ (X ∩ Y) ∪ (Xᶜ ∩ Yᶜ) := Or.inl ⟨ha, ha'⟩
  have hDb : b ∉ (X ∩ Y) ∪ (Xᶜ ∩ Yᶜ) := fun h => h.elim (fun h => hb' h.2) fun h => h.1 hb
  have hDc : c ∉ (X ∩ Y) ∪ (Xᶜ ∩ Yᶜ) := fun h => h.elim (fun h => hc h.1) fun h => h.2 hc'
  have hDd : d ∈ (X ∩ Y) ∪ (Xᶜ ∩ Yᶜ) := Or.inr ⟨hd, hd'⟩
  simp only [Fin.lt_def, Fin.le_def] at hX' hY' hD'
  rcases hX' with hX' | hX' <;> rcases hY' with hY' | hY' <;> rcases hD' with hD' | hD' <;>
  · rw [hX'] at ha hb hc hd
    rw [hY'] at ha' hb' hc' hd'
    rw [hD'] at hDa hDb hDc hDd
    omega

/-- **Footnote 3 is false for the corrected crossing property** (`fn3-false`), p. 297: all the partitions of a
set of four elements into two nonempty sets form a system with the property of `IsCrossingSystem`, and no
plant represents it. The system does not have the property as the theorem on crossing minimum cuts is
printed: `X = {0, 1}` and `Y = {1, 2}` meet, and the printed pair `(X ∪ Y, Xᶜ ∪ Yᶜ)` is
`({0, 1, 2}, {0, 2, 3})`, whose sets share `0` and `2`. -/
theorem fn3_false :
    IsCrossingSystem {X : Set (Fin 4) | X.Nonempty ∧ Xᶜ.Nonempty} ∧
      ¬ ∃ (W : Type) (_ : Finite W) (Γ : SimpleGraph W) (φ : Fin 4 → W),
        Represents Γ φ {X : Set (Fin 4) | X.Nonempty ∧ Xᶜ.Nonempty} := by
  refine ⟨⟨fun X hX => ⟨hX.2, by rw [compl_compl]; exact hX.1⟩, fun X hX => hX.1,
    fun X hX Y hY h₁ h₂ => ⟨h₁, h₂.mono (by
      rw [Set.compl_inter]
      exact Set.inter_subset_left.trans Set.subset_union_left)⟩⟩, ?_⟩
  rintro ⟨W, _, Γ, φ, h⟩
  have hmem : ∀ {S : Set (Fin 4)} (a b : Fin 4), a ∈ S → b ∉ S →
      S ∈ {X : Set (Fin 4) | X.Nonempty ∧ Xᶜ.Nonempty} := fun a b ha hb => ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  refine h.opposite_notMem (X := {0, 1}) (Y := {1, 2}) (fun X hX => hX.1)
    (fun X hX => ⟨hX.2, by rw [compl_compl]; exact hX.1⟩) (hmem 0 2 (by simp) (by simp))
    (hmem 1 0 (by simp) (by simp)) ⟨⟨1, by simp⟩, ⟨0, by simp⟩, ⟨2, by simp⟩, ⟨3, by simp⟩⟩
    (hmem 1 0 (by simp) (by simp))

/-! ### The main result from footnote 3 -/

/-- The unions of the opposite parts of two transversal minimum cuts have the weight `2ĉ` between them. -/
theorem not_isMinCut_opposite {E : Type*} [Finite E] {G : WeightedGraph V E}
    (hG : G.Connected) (hw : G.Positive) {X Y : Set V} (hX : G.IsMinCut X) (hY : G.IsMinCut Y)
    (hXY : Transversal X Y) : ¬ G.IsMinCut ((X ∩ Y) ∪ (Xᶜ ∩ Yᶜ)) := by
  intro hD
  obtain ⟨a, ha⟩ := hX.1
  obtain ⟨b, hb⟩ := hX.2.1
  have : Nontrivial V := ⟨a, b, fun h => hb (h ▸ ha)⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hXY
  have d₁₂ : Disjoint (X ∩ Y) (X ∩ Yᶜ) := Set.disjoint_left.2 fun z hz hz' => hz'.2 hz.2
  have d₁₃ : Disjoint (X ∩ Y) (Xᶜ ∩ Yᶜ) := Set.disjoint_left.2 fun z hz hz' => hz'.1 hz.1
  have d₁₄ : Disjoint (X ∩ Y) (Xᶜ ∩ Y) := Set.disjoint_left.2 fun z hz hz' => hz'.1 hz.1
  have d₂₃ : Disjoint (X ∩ Yᶜ) (Xᶜ ∩ Yᶜ) := Set.disjoint_left.2 fun z hz hz' => hz'.1 hz.1
  have d₂₄ : Disjoint (X ∩ Yᶜ) (Xᶜ ∩ Y) := Set.disjoint_left.2 fun z hz hz' => hz'.1 hz.1
  have d₃₄ : Disjoint (Xᶜ ∩ Yᶜ) (Xᶜ ∩ Y) := Set.disjoint_left.2 fun z hz hz' => hz.2 hz'.2
  have hcompl : ((X ∩ Y) ∪ (Xᶜ ∩ Yᶜ))ᶜ = (X ∩ Yᶜ) ∪ (Xᶜ ∩ Y) := by
    ext z
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_inter_iff]
    tauto
  obtain ⟨⟨-, -, w₁₂, w₂₃, w₃₄, w₄₁⟩, -⟩ := quadrangle hw h₁ h₂ h₄ h₃
    (by simp [d₁₂, d₁₃, d₁₄, d₂₃, d₂₄, d₃₄])
    (by
      ext z
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_univ, iff_true]
      tauto)
    (by rwa [Set.inter_union_compl])
    (by rwa [Set.inter_comm X, Set.inter_comm Xᶜ, Set.inter_union_compl])
  have hc := hD.cutWeight_eq
  rw [WeightedGraph.cutWeight_eq_add hcompl d₂₄, WeightedGraph.between_union_left d₁₃ d₁₂,
    WeightedGraph.between_union_left d₁₃ d₁₄, w₁₂, WeightedGraph.between_comm (Xᶜ ∩ Yᶜ), w₂₃, w₃₄,
    WeightedGraph.between_comm, w₄₁] at hc
  linarith [hG.minWeight_pos hw]

/-- **The main result, by another argument**: the minimum cuts satisfy the two conditions of the corrected
footnote 3, by the lemma on a quadrangle, so a plant represents them. The proof of the paper is that of
`main_result`. Dinitz and Nutov derive the main result in this way. -/
theorem main_result_of_exists_plant {E : Type*} [Finite E] (G : WeightedGraph V E)
    (hG : G.Connected) (hw : G.Positive) :
    ∃ (W : Type u) (_ : Finite W) (Γ : SimpleGraph W) (φ : V → W), IsPlant Γ ∧
      (∀ v₁ v₂, φ v₁ = φ v₂ ↔ ∀ X, G.IsMinCut X → (v₁ ∈ X ↔ v₂ ∈ X)) ∧
      pullCut φ '' (cPlant Γ G.minWeight).properCuts = G.minCuts := by
  have h : IsCrossingSystem {X | G.IsMinCut X} :=
    ⟨fun X hX => hX.compl, fun X hX => hX.1, fun X hX Y hY h₁ h₂ => crossing hw hX hY h₁ h₂⟩
  obtain ⟨W, hW, Γ, φ, hΓ, hφ, hcuts⟩ :=
    h.exists_plant fun X hX Y hY hXY => not_isMinCut_opposite hG hw hX hY hXY
  refine ⟨W, hW, Γ, φ, hΓ, hφ, ?_⟩
  -- Whether a cut is proper does not depend on the weights.
  exact hcuts

end Dinitz1976
