module

public import Dinitz1976.Defs

/-! # Section 2: finite systems of parallel cuts, and their bundles

The paper studies the p-cuts of a graph, and remarks (footnote 2) that only a finite system of parallel
partitions of a set matters. This file is about such a system `𝓛` on a set `V`, given by the sides of
its cuts: `X ∈ 𝓛` stands for the cut `(X, Xᶜ)` with its side `X` distinguished.

The paper's p-bundle `S(X) ∪ {R}`, for a cut `R = (X, Xᶜ)` and one of its sides `X`, is given by the
sides of its cuts that point away from it: `branches 𝓛 X` contains `Xᶜ` and, for each cut of
`S(X)`, the side contained in `X`. With the sides, a bundle that consists of one cut is determined by
the cut and the side `X`, as the paper requires. -/

@[expose] public section

namespace Dinitz1976

universe u

variable {V : Type u}

/-- A finite system of mutually parallel cuts of `V` with nonempty sides, given by the set of the sides
of its cuts. -/
structure IsParallelSystem (𝓛 : Set (Set V)) : Prop where
  finite : 𝓛.Finite
  compl_mem : ∀ X ∈ 𝓛, Xᶜ ∈ 𝓛
  nonempty : ∀ X ∈ 𝓛, X.Nonempty
  parallel : ∀ X ∈ 𝓛, ∀ Y ∈ 𝓛, ¬ Transversal X Y

/-- The cut `(Z, Zᶜ)` lies between the cuts `(X, Xᶜ)` and `(Y, Yᶜ)`, where `X` and `Y` are disjoint: it
separates `X` from `Y`. -/
def Separates (Z X Y : Set V) : Prop := (X ⊆ Z ∧ Y ⊆ Zᶜ) ∨ (X ⊆ Zᶜ ∧ Y ⊆ Z)

/-- The distinct cuts `(X, Xᶜ)` and `(Y, Yᶜ)` of `𝓛` are neighboring: no other cut of `𝓛` lies between
them, that is, separates a side of the first from a side of the second that is disjoint from it. -/
def Neighboring (𝓛 : Set (Set V)) (X Y : Set V) : Prop :=
  X ∈ 𝓛 ∧ Y ∈ 𝓛 ∧ Y ≠ X ∧ Y ≠ Xᶜ ∧
    ∀ X' ∈ ({X, Xᶜ} : Set (Set V)), ∀ Y' ∈ ({Y, Yᶜ} : Set (Set V)), Disjoint X' Y' →
      ∀ Z ∈ 𝓛, Separates Z X' Y' → Z = X ∨ Z = Xᶜ ∨ Z = Y ∨ Z = Yᶜ

/-- The bundle `S(X) ∪ {R}` of the cut `R = (X, Xᶜ)` and its side `X`, by the sides that point away from
it: `Xᶜ`, and the sides contained in `X` of the cuts that neighbor `R`. -/
def branches (𝓛 : Set (Set V)) (X : Set V) : Set (Set V) :=
  insert Xᶜ {Y | Y ⊂ X ∧ Neighboring 𝓛 X Y}

/-- A bundle of `𝓛`. When `𝓛` has no cut, there is one bundle, which is empty. -/
def IsBundle (𝓛 : Set (Set V)) (B : Set (Set V)) : Prop :=
  (∃ X ∈ 𝓛, B = branches 𝓛 X) ∨ (𝓛 = ∅ ∧ B = ∅)

/-- The vertex `v` is attributed to the bundle `B`: it is in none of the sides that point away from
`B`. -/
def Attributed (B : Set (Set V)) (v : V) : Prop := ∀ Y ∈ B, v ∉ Y

variable {𝓛 : Set (Set V)}

/-! ### Pairs of parallel cuts -/

theorem IsParallelSystem.cases (h : IsParallelSystem 𝓛) {X Y : Set V} (hX : X ∈ 𝓛) (hY : Y ∈ 𝓛) :
    X ⊆ Y ∨ Y ⊆ X ∨ Disjoint X Y ∨ Xᶜ ⊆ Y := by
  have := h.parallel X hX Y hY
  simp only [Transversal, not_and_or, Set.not_nonempty_iff_eq_empty] at this
  rcases this with h | h | h | h
  · exact Or.inr (Or.inr (Or.inl (Set.disjoint_iff_inter_eq_empty.2 h)))
  · exact Or.inl (by rwa [← Set.sdiff_eq, Set.sdiff_eq_empty] at h)
  · refine Or.inr (Or.inl ?_)
    rwa [Set.inter_comm, ← Set.sdiff_eq, Set.sdiff_eq_empty] at h
  · refine Or.inr (Or.inr (Or.inr ?_))
    rwa [← Set.sdiff_eq, Set.sdiff_eq_empty] at h

theorem IsParallelSystem.compl_nonempty (h : IsParallelSystem 𝓛) {X : Set V} (hX : X ∈ 𝓛) :
    Xᶜ.Nonempty := h.nonempty _ (h.compl_mem X hX)

theorem Neighboring.symm {X Y : Set V} (h : Neighboring 𝓛 X Y) : Neighboring 𝓛 Y X := by
  obtain ⟨hX, hY, h₁, h₂, h₃⟩ := h
  refine ⟨hY, hX, h₁.symm, fun h => h₂ (by rw [h, compl_compl]), fun Y' hY' X' hX' hd Z hZ hs => ?_⟩
  have := h₃ X' hX' Y' hY' hd.symm Z hZ (hs.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩))
  tauto

theorem neighboring_compl_right {X Y : Set V} (hY : Yᶜ ∈ 𝓛 ↔ Y ∈ 𝓛) :
    Neighboring 𝓛 X Yᶜ ↔ Neighboring 𝓛 X Y := by
  unfold Neighboring
  rw [compl_compl, Set.pair_comm Yᶜ Y, hY]
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄, h₅⟩
    exact ⟨h₁, h₂, fun h => h₄ (by rw [h]), fun h => h₃ (by rw [h, compl_compl]), fun X' hX' Y' hY' hd Z hZ hs => by
      have := h₅ X' hX' Y' hY' hd Z hZ hs
      tauto⟩
  · rintro ⟨h₁, h₂, h₃, h₄, h₅⟩
    exact ⟨h₁, h₂, fun h => h₄ (by rw [← h, compl_compl]), fun h => h₃ (compl_injective h), fun X' hX' Y' hY' hd Z hZ hs => by
      have := h₅ X' hX' Y' hY' hd Z hZ hs
      tauto⟩

theorem IsParallelSystem.compl_mem_iff (h : IsParallelSystem 𝓛) {X : Set V} : Xᶜ ∈ 𝓛 ↔ X ∈ 𝓛 :=
  ⟨fun hX => by simpa using h.compl_mem _ hX, h.compl_mem X⟩

theorem IsParallelSystem.neighboring_compl_right (h : IsParallelSystem 𝓛) {X Y : Set V} :
    Neighboring 𝓛 X Yᶜ ↔ Neighboring 𝓛 X Y :=
  Dinitz1976.neighboring_compl_right h.compl_mem_iff

theorem IsParallelSystem.neighboring_compl_left (h : IsParallelSystem 𝓛) {X Y : Set V} :
    Neighboring 𝓛 Xᶜ Y ↔ Neighboring 𝓛 X Y :=
  ⟨fun h' => (h.neighboring_compl_right.1 h'.symm).symm,
    fun h' => (h.neighboring_compl_right.2 h'.symm).symm⟩

/-- Two cuts with nested sides are neighboring when no other cut has a side between these. -/
theorem IsParallelSystem.neighboring_iff (h : IsParallelSystem 𝓛) {X Y : Set V} (hX : X ∈ 𝓛)
    (hY : Y ∈ 𝓛) (hXY : X ⊂ Y) :
    Neighboring 𝓛 X Y ↔ ∀ Z ∈ 𝓛, X ⊆ Z → Z ⊆ Y → Z = X ∨ Z = Y := by
  have hXn := h.nonempty X hX
  have hYc := h.compl_nonempty hY
  have key : ∀ {A B : Set V}, A.Nonempty → Disjoint A B → ¬ A ⊆ B := by
    rintro A B ⟨a, ha⟩ hd hAB
    exact Set.disjoint_left.1 hd ha (hAB ha)
  constructor
  · rintro ⟨-, -, -, -, h₅⟩ Z hZ hXZ hZY
    rcases h₅ X (Or.inl rfl) Yᶜ (Or.inr rfl)
      (Set.disjoint_compl_right_iff_subset.2 hXY.subset) Z hZ
      (Or.inl ⟨hXZ, Set.compl_subset_compl.2 hZY⟩) with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd hXZ (key hXn disjoint_compl_right)
    · exact Or.inr rfl
    · exact absurd hZY (key hYc disjoint_compl_left)
  · intro hcons
    refine ⟨hX, hY, hXY.ne', ?_, ?_⟩
    · rintro rfl
      exact key hXn disjoint_compl_right hXY.subset
    · rintro X' (rfl | rfl) Y' (rfl | rfl) hd Z hZ hs
      · exact absurd hXY.subset (key hXn hd)
      · rcases hs with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · have := hcons Z hZ h₁ (Set.compl_subset_compl.1 h₂)
          tauto
        · have := hcons Zᶜ (h.compl_mem Z hZ) h₁ (Set.compl_subset_comm.1 h₂)
          rw [compl_eq_comm, compl_eq_comm (y := Y)] at this
          rcases this with rfl | rfl <;> tauto
      · exact absurd (Set.disjoint_compl_left_iff_subset.1 hd) hXY.not_subset
      · exfalso
        obtain ⟨z, hz⟩ := hYc
        exact Set.disjoint_left.1 hd (fun hzX => hz (hXY.subset hzX)) hz

/-! ### Orientations

A bundle chooses one side of each cut of the system: the side that points away from it. These sides
form an *orientation*, whose maximal members are the branches of the bundle. This description of the
bundles does not depend on a choice of one of their cuts. -/

/-- An orientation of `𝓛`: one side of each cut, such that a side contained in a chosen one is chosen. -/
structure IsOrientation (𝓛 O : Set (Set V)) : Prop where
  subset : O ⊆ 𝓛
  compl_iff : ∀ X ∈ 𝓛, Xᶜ ∈ O ↔ X ∉ O
  down : ∀ X ∈ O, ∀ Y ∈ 𝓛, Y ⊆ X → Y ∈ O

/-- The maximal members of an orientation. -/
def tops (O : Set (Set V)) : Set (Set V) := {X | Maximal (· ∈ O) X}

/-- The orientation of the bundle of the cut `(X, Xᶜ)` and its side `X`. -/
def dart (𝓛 : Set (Set V)) (X : Set V) : Set (Set V) := {Y ∈ 𝓛 | Y ⊆ Xᶜ ∨ Y ⊂ X}

/-- The orientation of a vertex: the sides that do not contain it. -/
def sidesAvoiding (𝓛 : Set (Set V)) (v : V) : Set (Set V) := {Y ∈ 𝓛 | v ∉ Y}

theorem IsOrientation.eq_of_subset {O O' : Set (Set V)} (hO : IsOrientation 𝓛 O)
    (hO' : IsOrientation 𝓛 O') (h : O ⊆ O') : O = O' := by
  refine h.antisymm fun X hX => ?_
  by_contra hXO
  exact (hO'.compl_iff X (hO'.subset hX)).1 (h ((hO.compl_iff X (hO'.subset hX)).2 hXO)) hX

theorem IsOrientation.not_compl_subset {O : Set (Set V)} (hO : IsOrientation 𝓛 O) {X Y : Set V}
    (hX : X ∈ O) (hY : Y ∈ O) (h : IsParallelSystem 𝓛) : ¬ Xᶜ ⊆ Y := fun hXY =>
  (hO.compl_iff X (hO.subset hX)).1 (hO.down Y hY _ (h.compl_mem X (hO.subset hX)) hXY) hX

theorem IsOrientation.exists_tops {O : Set (Set V)} (hO : IsOrientation 𝓛 O)
    (h : IsParallelSystem 𝓛) {X : Set V} (hX : X ∈ O) : ∃ Y ∈ tops O, X ⊆ Y := by
  obtain ⟨Y, hXY, hY⟩ := (h.finite.subset hO.subset).exists_le_maximal hX
  exact ⟨Y, hY, hXY⟩

theorem IsOrientation.mem_iff {O : Set (Set V)} (hO : IsOrientation 𝓛 O) (h : IsParallelSystem 𝓛)
    {X : Set V} : X ∈ O ↔ X ∈ 𝓛 ∧ ∃ Y ∈ tops O, X ⊆ Y :=
  ⟨fun hX => ⟨hO.subset hX, hO.exists_tops h hX⟩, fun ⟨hX, Y, hY, hXY⟩ => hO.down Y hY.prop X hX hXY⟩

theorem IsOrientation.eq_of_tops_eq {O O' : Set (Set V)} (hO : IsOrientation 𝓛 O)
    (hO' : IsOrientation 𝓛 O') (h : IsParallelSystem 𝓛) (he : tops O = tops O') : O = O' := by
  ext X
  rw [hO.mem_iff h, hO'.mem_iff h, he]

theorem IsOrientation.disjoint_tops {O : Set (Set V)} (hO : IsOrientation 𝓛 O)
    (h : IsParallelSystem 𝓛) {X Y : Set V} (hX : X ∈ tops O) (hY : Y ∈ tops O) (hne : X ≠ Y) :
    Disjoint X Y := by
  rcases h.cases (hO.subset hX.prop) (hO.subset hY.prop) with h' | h' | h' | h'
  · exact absurd (h'.antisymm (hX.le_of_ge hY.prop h')) hne
  · exact absurd ((hY.le_of_ge hX.prop h').antisymm h') hne
  · exact h'
  · exact absurd h' (hO.not_compl_subset hX.prop hY.prop h)

theorem IsParallelSystem.isOrientation_dart (h : IsParallelSystem 𝓛) {X : Set V} (hX : X ∈ 𝓛) :
    IsOrientation 𝓛 (dart 𝓛 X) := by
  obtain ⟨x, hx⟩ := h.nonempty X hX
  obtain ⟨x', hx'⟩ := h.compl_nonempty hX
  refine ⟨fun Y hY => hY.1, fun Y hY => ?_, fun Y hY Z hZ hZY => ⟨hZ, ?_⟩⟩
  · constructor
    · rintro ⟨-, h₁⟩ ⟨-, h₂⟩
      obtain ⟨y, hy⟩ := h.nonempty Y hY
      rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
      · by_cases hxY : x ∈ Y
        · exact h₂ hxY hx
        · exact h₁ hxY hx
      · exact h₂.not_subset (Set.compl_subset_compl.1 h₁)
      · exact h₁.not_subset (Set.subset_compl_comm.1 h₂)
      · by_cases hxY : x' ∈ Y
        · exact hx' (h₂.subset hxY)
        · exact hx' (h₁.subset hxY)
    · intro hYO
      refine ⟨h.compl_mem Y hY, ?_⟩
      have h₁ : ¬ Y ⊆ Xᶜ := fun h' => hYO ⟨hY, Or.inl h'⟩
      have h₂ : ¬ Y ⊂ X := fun h' => hYO ⟨hY, Or.inr h'⟩
      rcases h.cases hY hX with h' | h' | h' | h'
      · rcases h'.eq_or_ssubset with rfl | h'
        · exact Or.inl subset_rfl
        · exact absurd h' h₂
      · exact Or.inl (Set.compl_subset_compl.2 h')
      · exact absurd (Set.subset_compl_iff_disjoint_right.2 h') h₁
      · rcases h'.eq_or_ssubset with h' | h'
        · exact absurd (by rw [← h', compl_compl]) h₁
        · exact Or.inr h'
  · rcases hY.2 with h' | h'
    · exact Or.inl (hZY.trans h')
    · exact Or.inr (hZY.trans_ssubset h')

theorem IsParallelSystem.compl_mem_tops_dart (h : IsParallelSystem 𝓛) {X : Set V} (hX : X ∈ 𝓛) :
    Xᶜ ∈ tops (dart 𝓛 X) := by
  refine ⟨⟨h.compl_mem X hX, Or.inl subset_rfl⟩, ?_⟩
  rintro Y ⟨hY, h' | h'⟩ hXY
  · exact h'
  · obtain ⟨x', hx'⟩ := h.compl_nonempty hX
    exact absurd (h'.subset (hXY hx')) hx'

/-- The branches of a bundle are the maximal members of its orientation. -/
theorem IsParallelSystem.tops_dart (h : IsParallelSystem 𝓛) {X : Set V} (hX : X ∈ 𝓛) :
    tops (dart 𝓛 X) = branches 𝓛 X := by
  ext Y
  constructor
  · intro hY
    obtain ⟨hY𝓛, h' | h'⟩ := hY.prop
    · exact Or.inl (h'.antisymm (hY.le_of_ge (h.compl_mem_tops_dart hX).prop h'))
    · refine Or.inr ⟨h', ((h.neighboring_iff hY𝓛 hX h').2 fun Z hZ hYZ hZX => ?_).symm⟩
      rcases hZX.eq_or_ssubset with hZX | hZX
      · exact Or.inr hZX
      · exact Or.inl ((hY.le_of_ge ⟨hZ, Or.inr hZX⟩ hYZ).antisymm hYZ)
  · rintro (rfl | ⟨hYX, hn⟩)
    · exact h.compl_mem_tops_dart hX
    · have hY𝓛 := hn.2.1
      refine ⟨⟨hY𝓛, Or.inr hYX⟩, ?_⟩
      rintro Z ⟨hZ, h' | h'⟩ hYZ
      · obtain ⟨y, hy⟩ := h.nonempty Y hY𝓛
        exact absurd (hYX.subset hy) (h' (hYZ hy))
      · rcases (h.neighboring_iff hY𝓛 hX hYX).1 hn.symm Z hZ hYZ h'.subset with rfl | rfl
        · exact subset_rfl
        · exact absurd rfl h'.ne

/-- An orientation is that of each of its maximal members. -/
theorem IsOrientation.eq_dart {O : Set (Set V)} (hO : IsOrientation 𝓛 O) (h : IsParallelSystem 𝓛)
    {X : Set V} (hX : X ∈ tops O) : O = dart 𝓛 Xᶜ := by
  have hX𝓛 := hO.subset hX.prop
  refine hO.eq_of_subset (h.isOrientation_dart (h.compl_mem X hX𝓛)) fun Y hY => ?_
  refine ⟨hO.subset hY, ?_⟩
  rw [compl_compl]
  rcases h.cases hX𝓛 (hO.subset hY) with h' | h' | h' | h'
  · exact Or.inl (hX.le_of_ge hY h')
  · exact Or.inl h'
  · refine Or.inr ((Set.subset_compl_iff_disjoint_left.2 h').ssubset_of_ne ?_)
    rintro rfl
    exact (hO.compl_iff X hX𝓛).1 hY hX.prop
  · exact absurd h' (hO.not_compl_subset hX.prop hY h)

/-- The bundles are the sets of maximal members of the orientations. -/
theorem IsParallelSystem.isBundle_iff (h : IsParallelSystem 𝓛) {B : Set (Set V)} :
    IsBundle 𝓛 B ↔ ∃ O, IsOrientation 𝓛 O ∧ tops O = B := by
  constructor
  · rintro (⟨X, hX, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨_, h.isOrientation_dart hX, h.tops_dart hX⟩
    · refine ⟨∅, ⟨subset_rfl, fun X hX => hX.elim, fun X hX => hX.elim⟩, ?_⟩
      ext X
      exact ⟨fun hX => hX.prop, fun hX => hX.elim⟩
  · rintro ⟨O, hO, rfl⟩
    by_cases hL : 𝓛 = ∅
    · subst hL
      right
      refine ⟨rfl, ?_⟩
      ext X
      exact ⟨fun hX => hO.subset hX.prop, fun hX => hX.elim⟩
    · obtain ⟨X, hX⟩ := Set.ne_empty_iff_nonempty.1 hL
      obtain ⟨Z, hZ⟩ : O.Nonempty := by
        by_cases hXO : X ∈ O
        · exact ⟨X, hXO⟩
        · exact ⟨_, (hO.compl_iff X hX).2 hXO⟩
      obtain ⟨Y, hY, -⟩ := hO.exists_tops h hZ
      have hY' := h.compl_mem Y (hO.subset hY.prop)
      exact Or.inl ⟨Yᶜ, hY', by rw [← h.tops_dart hY', ← hO.eq_dart h hY]⟩

theorem IsParallelSystem.isOrientation_sidesAvoiding (h : IsParallelSystem 𝓛) (v : V) :
    IsOrientation 𝓛 (sidesAvoiding 𝓛 v) := by
  refine ⟨fun Y hY => hY.1, fun Y hY => ?_, fun Y hY Z hZ hZY => ⟨hZ, fun hv => hY.2 (hZY hv)⟩⟩
  simp only [sidesAvoiding, Set.mem_ofPred_eq, Set.mem_compl_iff, not_not, hY, h.compl_mem Y hY,
    true_and]

theorem IsOrientation.attributed_iff {O : Set (Set V)} (hO : IsOrientation 𝓛 O)
    (h : IsParallelSystem 𝓛) {v : V} : Attributed (tops O) v ↔ O = sidesAvoiding 𝓛 v := by
  constructor
  · intro hv
    refine hO.eq_of_subset (h.isOrientation_sidesAvoiding v) fun Y hY => ⟨hO.subset hY, fun hvY => ?_⟩
    obtain ⟨Z, hZ, hYZ⟩ := hO.exists_tops h hY
    exact hv Z hZ (hYZ hvY)
  · rintro rfl Y hY
    exact hY.prop.2

/-! ### The claims of Section 2 on bundles -/

/-- **A cut of the system that separates `X` does not separate `Xᶜ`** (`not-both`), p. 294. The
original gives the reason, the definition of a p-cut: the cuts of the system are parallel. -/
theorem IsParallelSystem.not_separate_both (h : IsParallelSystem 𝓛) {X Y : Set V} (hX : X ∈ 𝓛)
    (hY : Y ∈ 𝓛) (h₁ : (X ∩ Y).Nonempty) (h₂ : (X ∩ Yᶜ).Nonempty) :
    ¬ ((Xᶜ ∩ Y).Nonempty ∧ (Xᶜ ∩ Yᶜ).Nonempty) := fun h₃ =>
  h.parallel X hX Y hY ⟨h₁, h₂, h₃.1, h₃.2⟩

/-- **The cuts of a bundle are pairwise neighboring** (`neighboring`), p. 294. -/
theorem IsParallelSystem.neighboring_of_mem_branches (h : IsParallelSystem 𝓛) {X Y Z : Set V}
    (hX : X ∈ 𝓛) (hY : Y ∈ branches 𝓛 X) (hZ : Z ∈ branches 𝓛 X) (hYZ : Y ≠ Z) :
    Neighboring 𝓛 Y Z := by
  have hO := h.isOrientation_dart hX
  rw [← h.tops_dart hX] at hY hZ
  have hY𝓛 := hO.subset hY.prop
  have hZ𝓛 := hO.subset hZ.prop
  have hsub : Y ⊂ Zᶜ := by
    refine (Set.subset_compl_iff_disjoint_right.2 (hO.disjoint_tops h hY hZ hYZ)).ssubset_of_ne ?_
    rintro rfl
    exact (hO.compl_iff Z hZ𝓛).1 hY.prop hZ.prop
  rw [← h.neighboring_compl_right, h.neighboring_iff hY𝓛 (h.compl_mem Z hZ𝓛) hsub]
  intro W hW hYW hWZ
  by_cases hWO : W ∈ dart 𝓛 X
  · exact Or.inl ((hY.le_of_ge hWO hYW).antisymm hYW)
  · have hWO' := (hO.compl_iff W hW).2 hWO
    have hZW : Z ⊆ Wᶜ := Set.subset_compl_comm.1 hWZ
    right
    rw [hZW.antisymm (hZ.le_of_ge hWO' hZW), compl_compl]

/-- **A bundle is determined by each of its cuts and the side that contains it** (`canonical`),
p. 294: the original's identity `S(X') ∪ R' = S(X) ∪ R` for a cut `R' = (X', X̄')` of `S(X)` such that
`R` separates `X'`. -/
theorem IsParallelSystem.branches_eq_of_mem (h : IsParallelSystem 𝓛) {X Y : Set V} (hX : X ∈ 𝓛)
    (hY : Y ∈ branches 𝓛 X) : branches 𝓛 Yᶜ = branches 𝓛 X := by
  -- The cuts of the bundle neighbor `(Y, Yᶜ)` and are on its side `Yᶜ`.
  have key : ∀ {A C : Set V}, A ∈ 𝓛 → C ∈ branches 𝓛 A → branches 𝓛 A ⊆ branches 𝓛 Cᶜ := by
    intro A C hA hC Z hZ
    by_cases hZC : Z = C
    · exact Or.inl (by rw [hZC, compl_compl])
    · have hn := h.neighboring_of_mem_branches hA hC hZ fun he => hZC he.symm
      rw [← h.tops_dart hA] at hC hZ
      have hd := (h.isOrientation_dart hA).disjoint_tops h hZ hC hZC
      refine Or.inr ⟨(Set.subset_compl_iff_disjoint_right.2 hd).ssubset_of_ne fun he => ?_,
        h.neighboring_compl_left.2 hn⟩
      exact hn.2.2.2.1 he
  have hY𝓛 : Y ∈ 𝓛 := by
    rw [← h.tops_dart hX] at hY
    exact hY.prop.1
  refine Set.Subset.antisymm ?_ (key hX hY)
  simpa only [compl_compl] using key (h.compl_mem Y hY𝓛) (key hX hY (Or.inl rfl))

theorem exists_isBundle (𝓛 : Set (Set V)) : ∃ B, IsBundle 𝓛 B := by
  by_cases hL : 𝓛 = ∅
  · exact ⟨∅, Or.inr ⟨hL, rfl⟩⟩
  · obtain ⟨X, hX⟩ := Set.ne_empty_iff_nonempty.1 hL
    exact ⟨_, Or.inl ⟨X, hX, rfl⟩⟩

/-- **Pairwise neighboring cuts are in one bundle** (`maximal-in-bundle`), p. 294. The claim is the
translation's: it adds the word "(maximal)" to the sentence that defines the bundle ("each (maximal)
collection of pairwise neighboring p-cuts is constructed canonically"). The original defines the bundle
as the collection `S(X) ∪ R`, the neighbors of `R` being taken on one side only, and does not state
the claim. -/
theorem IsParallelSystem.exists_bundle_of_pairwise (h : IsParallelSystem 𝓛)
    {𝓡 : Set (Sym2 (Set V))} (h𝓡 : ∀ R ∈ 𝓡, ∃ X ∈ 𝓛, R = s(X, Xᶜ))
    (hp : ∀ X Y : Set V, s(X, Xᶜ) ∈ 𝓡 → s(Y, Yᶜ) ∈ 𝓡 → s(X, Xᶜ) ≠ s(Y, Yᶜ) → Neighboring 𝓛 X Y) :
    ∃ B, IsBundle 𝓛 B ∧ 𝓡 ⊆ (fun Y => s(Y, Yᶜ)) '' B := by
  by_cases h₂ : ∃ X Y : Set V, s(X, Xᶜ) ∈ 𝓡 ∧ s(Y, Yᶜ) ∈ 𝓡 ∧ Y ⊂ X
  · -- The bundle of `(X, Xᶜ)` and its side `X` contains all the cuts: one on the other side of
    -- `(X, Xᶜ)` would be separated from `(Y, Yᶜ)` by `(X, Xᶜ)`.
    obtain ⟨X, Y, hX, hY, hYX⟩ := h₂
    have mem_of : ∀ Z : Set V, s(Z, Zᶜ) ∈ 𝓡 → Z ∈ 𝓛 := by
      intro Z hZ
      obtain ⟨X', hX', he⟩ := h𝓡 _ hZ
      rcases Sym2.eq_iff.1 he with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact hX'
      · exact h.compl_mem _ hX'
    have hX𝓛 := mem_of X hX
    have hY𝓛 := mem_of Y hY
    refine ⟨branches 𝓛 X, Or.inl ⟨X, hX𝓛, rfl⟩, ?_⟩
    have key : ∀ Z : Set V, s(Z, Zᶜ) ∈ 𝓡 → s(X, Xᶜ) ≠ s(Z, Zᶜ) → ¬ Z ⊂ Xᶜ := by
      intro Z hZ hne hZX
      have hZ𝓛 := mem_of Z hZ
      have hXZ : X ⊂ Zᶜ := by
        rw [← compl_lt_compl_iff_lt, compl_compl]
        exact hZX
      have hYZ : Y ⊂ Zᶜ := hYX.trans hXZ
      have hneq : s(Y, Yᶜ) ≠ s(Z, Zᶜ) := by
        intro he
        obtain ⟨y, hy⟩ := h.nonempty Y hY𝓛
        rcases Sym2.eq_iff.1 he with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact hYZ.subset hy hy
        · exact hYZ.ne rfl
      have hn := (h.neighboring_iff hY𝓛 (h.compl_mem Z hZ𝓛) hYZ).1
        (h.neighboring_compl_right.2 (hp Y Z hY hZ hneq)) X hX𝓛 hYX.subset hXZ.subset
      rcases hn with rfl | rfl
      · exact hYX.ne rfl
      · exact hXZ.ne rfl
    intro R hR
    obtain ⟨Z, hZ, rfl⟩ := h𝓡 R hR
    by_cases hne : s(X, Xᶜ) = s(Z, Zᶜ)
    · exact ⟨Xᶜ, Or.inl rfl, by simp only [compl_compl]; rw [Sym2.eq_swap, hne]⟩
    · have hR' : s(Zᶜ, Zᶜᶜ) ∈ 𝓡 := by rwa [compl_compl, Sym2.eq_swap]
      have hne' : s(X, Xᶜ) ≠ s(Zᶜ, Zᶜᶜ) := by rwa [compl_compl, Sym2.eq_swap (a := Zᶜ)]
      have h₁ := key Z hR hne
      have h₂ := key Zᶜ hR' hne'
      have hn := hp X Z hX hR hne
      have hZne : Z ≠ X := hn.2.2.1
      have hZne' : Z ≠ Xᶜ := hn.2.2.2.1
      rcases h.cases hZ hX𝓛 with h' | h' | h' | h'
      · exact ⟨Z, Or.inr ⟨h'.ssubset_of_ne hZne, hn⟩, rfl⟩
      · refine absurd ((Set.compl_subset_compl.2 h').ssubset_of_ne ?_) h₂
        exact fun he => hZne (compl_injective he)
      · exact absurd ((Set.subset_compl_iff_disjoint_right.2 h').ssubset_of_ne hZne') h₁
      · refine ⟨Zᶜ, Or.inr ⟨h'.ssubset_of_ne fun he => hZne' (by rw [← he, compl_compl]),
          h.neighboring_compl_right.2 hn⟩, ?_⟩
        simp only [compl_compl]
        exact Sym2.eq_swap
  · -- There is at most one cut.
    have hsub : ∀ X Y : Set V, s(X, Xᶜ) ∈ 𝓡 → s(Y, Yᶜ) ∈ 𝓡 → X ∈ 𝓛 → Y ∈ 𝓛 →
        s(X, Xᶜ) = s(Y, Yᶜ) := by
      intro X Y hX hY hX𝓛 hY𝓛
      by_contra hne
      have hn := hp X Y hX hY hne
      have hX' : s(Xᶜ, Xᶜᶜ) ∈ 𝓡 := by rwa [compl_compl, Sym2.eq_swap]
      have hY' : s(Yᶜ, Yᶜᶜ) ∈ 𝓡 := by rwa [compl_compl, Sym2.eq_swap]
      rcases h.cases hX𝓛 hY𝓛 with h' | h' | h' | h'
      · exact h₂ ⟨Y, X, hY, hX, h'.ssubset_of_ne hn.2.2.1.symm⟩
      · exact h₂ ⟨X, Y, hX, hY, h'.ssubset_of_ne hn.2.2.1⟩
      · exact h₂ ⟨Xᶜ, Y, hX', hY,
          (Set.subset_compl_iff_disjoint_left.2 h').ssubset_of_ne hn.2.2.2.1⟩
      · exact h₂ ⟨Y, Xᶜ, hY, hX', h'.ssubset_of_ne hn.2.2.2.1.symm⟩
    by_cases hemp : 𝓡 = ∅
    · obtain ⟨B, hB⟩ := exists_isBundle 𝓛
      exact ⟨B, hB, hemp ▸ Set.empty_subset _⟩
    · obtain ⟨R, hR⟩ := Set.ne_empty_iff_nonempty.1 hemp
      obtain ⟨X, hX, rfl⟩ := h𝓡 R hR
      refine ⟨branches 𝓛 X, Or.inl ⟨X, hX, rfl⟩, fun R' hR' => ?_⟩
      obtain ⟨Y, hY, rfl⟩ := h𝓡 R' hR'
      refine ⟨Xᶜ, Or.inl rfl, ?_⟩
      simp only [compl_compl]
      rw [Sym2.eq_swap, hsub X Y hR hR' hX hY]

/-- **Every vertex is attributed to exactly one bundle** (`attributed`), p. 294. -/
theorem IsParallelSystem.existsUnique_attributed (h : IsParallelSystem 𝓛) (v : V) :
    ∃! B, IsBundle 𝓛 B ∧ Attributed B v := by
  have hO := h.isOrientation_sidesAvoiding v
  refine ⟨tops (sidesAvoiding 𝓛 v), ⟨h.isBundle_iff.2 ⟨_, hO, rfl⟩, (hO.attributed_iff h).2 rfl⟩, ?_⟩
  rintro B ⟨hB, hv⟩
  obtain ⟨O, hO', rfl⟩ := h.isBundle_iff.1 hB
  rw [(hO'.attributed_iff h).1 hv]

/-- The rule of p. 294 of the original for the vertices of a bundle, given by the sides `B` that
point away from it: `v` lies between any two distinct cuts of the bundle, that is, in neither of
their sides in `B`. -/
def AttributedAsPrinted (B : Set (Set V)) (v : V) : Prop :=
  ∀ Y ∈ B, ∀ Y' ∈ B, Y ≠ Y' → v ∉ Y ∧ v ∉ Y'

/-- Two cuts of a set of three elements are not transversal: that needs four disjoint nonempty
parts. -/
theorem not_transversal_fin_three (X Y : Set (Fin 3)) : ¬ Transversal X Y := by
  rintro ⟨⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩, ⟨c, hc, hc'⟩, ⟨d, hd, hd'⟩⟩
  have hab : a.val ≠ b.val := fun h => hb' (Fin.ext h ▸ ha')
  have hac : a.val ≠ c.val := fun h => hc (Fin.ext h ▸ ha)
  have had : a.val ≠ d.val := fun h => hd (Fin.ext h ▸ ha)
  have hbc : b.val ≠ c.val := fun h => hc (Fin.ext h ▸ hb)
  have hbd : b.val ≠ d.val := fun h => hd (Fin.ext h ▸ hb)
  have hcd : c.val ≠ d.val := fun h => hd' (Fin.ext h ▸ hc')
  omega

/-- **The attribution of the vertices to the bundles is false as printed** (`attributed-false`),
p. 294 of the original. The original puts a vertex in a bundle when it lies between any two cuts of
the bundle (`AttributedAsPrinted`), and says that every vertex lies in exactly one bundle. For a
bundle with one cut, the condition holds for every vertex. The sides of the p-cuts of the path
`0 - 1 - 2` form the system `𝓛 = {{0}, {1, 2}, {0, 1}, {2}}`. The bundles `branches 𝓛 {0}` and
`branches 𝓛 {2}`, at the ends of the path, have one cut each, and the vertex `1` lies in both, as
well as in the bundle of the two cuts. The translation adds a rule for a bundle with one cut, which
`Attributed` follows, and with it every vertex is attributed to exactly one bundle
(`IsParallelSystem.existsUnique_attributed`). -/
theorem attributed_false :
    IsParallelSystem ({{0}, {1, 2}, {0, 1}, {2}} : Set (Set (Fin 3))) ∧
      ¬ ∀ v, ∃! B, IsBundle ({{0}, {1, 2}, {0, 1}, {2}} : Set (Set (Fin 3))) B ∧
        AttributedAsPrinted B v := by
  have c₀ : ({0} : Set (Fin 3))ᶜ = {1, 2} := by
    ext v
    fin_cases v <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.reduceEq, zero_ne_one,
      one_ne_zero, or_false, or_true, or_self, not_true_eq_false, not_false_eq_true]
  have c₂ : ({2} : Set (Fin 3))ᶜ = {0, 1} := by
    ext v
    fin_cases v <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.reduceEq, zero_ne_one,
      one_ne_zero, or_false, or_true, or_self, not_true_eq_false, not_false_eq_true]
  have h : IsParallelSystem ({{0}, {1, 2}, {0, 1}, {2}} : Set (Set (Fin 3))) := by
    refine ⟨Set.toFinite _, ?_, ?_, fun X _ Y _ => not_transversal_fin_three X Y⟩
    · rintro X (rfl | rfl | rfl | rfl)
      · rw [c₀]
        exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      · rw [← c₀, compl_compl]
        exact Set.mem_insert _ _
      · rw [← c₂, compl_compl]
        exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
      · rw [c₂]
        exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    · rintro X (rfl | rfl | rfl | rfl)
      exacts [Set.singleton_nonempty _, Set.insert_nonempty _ _, Set.insert_nonempty _ _,
        Set.singleton_nonempty _]
  refine ⟨h, fun hu => ?_⟩
  -- The bundle of a cut and its side of one element consists of this cut.
  have single : ∀ x : Fin 3, branches {{0}, {1, 2}, {0, 1}, {2}} {x} = {{x}ᶜ} := by
    intro x
    have : {Y | Y ⊂ {x} ∧ Neighboring {{0}, {1, 2}, {0, 1}, {2}} {x} Y} = ∅ :=
      Set.eq_empty_of_forall_notMem fun Y hY =>
        (h.nonempty Y hY.2.2.1).ne_empty (Set.ssubset_singleton_iff.1 hY.1)
    rw [branches, this, insert_empty_eq]
  -- The rule holds for every vertex and a bundle with one cut.
  have one : ∀ Z : Set (Fin 3), AttributedAsPrinted {Z} 1 := by
    rintro Z Y rfl Y' rfl hne
    exact absurd rfl hne
  obtain ⟨B, -, hB⟩ := hu 1
  have e₀ := hB _ ⟨Or.inl ⟨{0}, Set.mem_insert _ _, (single 0).symm⟩, one _⟩
  have e₂ := hB _ ⟨Or.inl ⟨{2}, Set.mem_insert_of_mem _
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)), (single 2).symm⟩, one _⟩
  rw [← e₂, Set.singleton_eq_singleton_iff, compl_inj_iff, Set.singleton_eq_singleton_iff] at e₀
  simp only [Fin.reduceEq] at e₀

/-- A bundle that contains the side `X` is the bundle of the cut `(X, Xᶜ)` and its side `Xᶜ`. -/
theorem IsParallelSystem.eq_branches_of_mem (h : IsParallelSystem 𝓛) {B : Set (Set V)}
    (hB : IsBundle 𝓛 B) {X : Set V} (hX : X ∈ B) : X ∈ 𝓛 ∧ B = branches 𝓛 Xᶜ := by
  obtain ⟨O, hO, rfl⟩ := h.isBundle_iff.1 hB
  have hX𝓛 := hO.subset hX.prop
  exact ⟨hX𝓛, by rw [← h.tops_dart (h.compl_mem X hX𝓛), ← hO.eq_dart h hX]⟩

theorem IsParallelSystem.disjoint_of_mem (h : IsParallelSystem 𝓛) {B : Set (Set V)}
    (hB : IsBundle 𝓛 B) {X Y : Set V} (hX : X ∈ B) (hY : Y ∈ B) (hne : X ≠ Y) : Disjoint X Y := by
  obtain ⟨O, hO, rfl⟩ := h.isBundle_iff.1 hB
  exact hO.disjoint_tops h hX hY hne

/-- **The attributed vertices are those between any two cuts of the bundle** (`attributed-between`), p. 294.
A vertex lies between the cuts of two disjoint sides `Y` and `Y'` when it is in neither. For a bundle with
one cut, given by its side `Y`, the attributed vertices are those of `Yᶜ`: the translation adds this rule,
and for such a bundle the original's condition holds for every vertex (`attributed_false`). -/
theorem attributed_iff_between {B : Set (Set V)} {v : V} :
    (B.Nontrivial → (Attributed B v ↔ ∀ Y ∈ B, ∀ Y' ∈ B, Y ≠ Y' → v ∈ Yᶜ ∩ Y'ᶜ)) ∧
      ∀ Y, B = {Y} → (Attributed B v ↔ v ∈ Yᶜ) := by
  refine ⟨fun hB => ⟨fun h Y hY Y' hY' _ => ⟨h Y hY, h Y' hY'⟩, fun h Y hY => ?_⟩, ?_⟩
  · obtain ⟨Y', hY', hne⟩ := hB.exists_ne Y
    exact (h Y hY Y' hY' hne.symm).1
  · rintro Y rfl
    simp [Attributed]

/-- **Two distinct bundles share at most one cut** (`shared-cut`), p. 294. -/
theorem IsParallelSystem.shared_cut_unique (h : IsParallelSystem 𝓛) {B B' : Set (Set V)}
    (hB : IsBundle 𝓛 B) (hB' : IsBundle 𝓛 B') (hne : B ≠ B') {X Y : Set V}
    (hX : (X ∈ B ∨ Xᶜ ∈ B) ∧ (X ∈ B' ∨ Xᶜ ∈ B')) (hY : (Y ∈ B ∨ Yᶜ ∈ B) ∧ (Y ∈ B' ∨ Yᶜ ∈ B')) :
    s(X, Xᶜ) = s(Y, Yᶜ) := by
  -- A shared cut points away from the two bundles by its two sides.
  have opp : ∀ Z : Set V, Z ∈ B → (Z ∈ B' ∨ Zᶜ ∈ B') → Zᶜ ∈ B' := by
    rintro Z hZ (hZ' | hZ')
    · exact absurd ((h.eq_branches_of_mem hB hZ).2.trans (h.eq_branches_of_mem hB' hZ').2.symm) hne
    · exact hZ'
  have norm : ∀ Z : Set V, (Z ∈ B ∨ Zᶜ ∈ B) ∧ (Z ∈ B' ∨ Zᶜ ∈ B') →
      ∃ Z', s(Z, Zᶜ) = s(Z', Z'ᶜ) ∧ Z' ∈ B ∧ Z'ᶜ ∈ B' := by
    rintro Z ⟨hZ | hZ, hZ'⟩
    · exact ⟨Z, rfl, hZ, opp Z hZ hZ'⟩
    · refine ⟨Zᶜ, by rw [compl_compl, Sym2.eq_swap], hZ, opp Zᶜ hZ ?_⟩
      rwa [compl_compl, or_comm]
  obtain ⟨X', heX, hX₁, hX₂⟩ := norm X hX
  obtain ⟨Y', heY, hY₁, hY₂⟩ := norm Y hY
  rw [heX, heY]
  by_cases he : X' = Y'
  · rw [he]
  · have h₁ := Set.subset_compl_iff_disjoint_right.2 (h.disjoint_of_mem hB hX₁ hY₁ he)
    have h₂ := Set.subset_compl_iff_disjoint_right.2
      (h.disjoint_of_mem hB' hX₂ hY₂ fun he' => he (compl_injective he'))
    rw [compl_compl] at h₂
    have : X' = Y'ᶜ := h₁.antisymm (Set.compl_subset_comm.1 h₂)
    rw [this, compl_compl, Sym2.eq_swap]

/-- **Every cut belongs to two bundles, on its two sides** (`two-bundles`), p. 294. -/
theorem IsParallelSystem.bundles_of_cut (h : IsParallelSystem 𝓛) {X : Set V} (hX : X ∈ 𝓛) :
    branches 𝓛 X ≠ branches 𝓛 Xᶜ ∧
      ∀ B, IsBundle 𝓛 B ∧ (X ∈ B ∨ Xᶜ ∈ B) ↔ B = branches 𝓛 X ∨ B = branches 𝓛 Xᶜ := by
  have hXc := h.compl_mem X hX
  have h₁ : Xᶜ ∈ branches 𝓛 X := Or.inl rfl
  have h₂ : X ∈ branches 𝓛 Xᶜ := Or.inl (compl_compl X).symm
  constructor
  · intro he
    have hO := h.isOrientation_dart hX
    have hX' : X ∈ tops (dart 𝓛 X) := by rwa [h.tops_dart hX, he]
    exact (hO.compl_iff X hX).1 (h.compl_mem_tops_dart hX).prop hX'.prop
  · intro B
    constructor
    · rintro ⟨hB, hXB | hXB⟩
      · exact Or.inr (h.eq_branches_of_mem hB hXB).2
      · left
        rw [(h.eq_branches_of_mem hB hXB).2, compl_compl]
    · rintro (rfl | rfl)
      · exact ⟨Or.inl ⟨X, hX, rfl⟩, Or.inr h₁⟩
      · exact ⟨Or.inl ⟨Xᶜ, hXc, rfl⟩, Or.inl h₂⟩

/-- The cuts of `𝓛` that separate `v₁` from `v₂`, each by its side that contains `v₁`. -/
def chain (𝓛 : Set (Set V)) (v₁ v₂ : V) : Set (Set V) := {X ∈ 𝓛 | v₁ ∈ X ∧ v₂ ∉ X}

/-- **The cuts that separate two vertices form a chain** (`chain`), p. 295. -/
theorem IsParallelSystem.chain_total (h : IsParallelSystem 𝓛) {v₁ v₂ : V} {X Y : Set V}
    (hX : X ∈ chain 𝓛 v₁ v₂) (hY : Y ∈ chain 𝓛 v₁ v₂) : X ⊆ Y ∨ Y ⊆ X := by
  rcases h.cases hX.1 hY.1 with h' | h' | h' | h'
  · exact Or.inl h'
  · exact Or.inr h'
  · exact absurd hY.2.1 (Set.disjoint_left.1 h' hX.2.1)
  · exact absurd (h' hX.2.2) hY.2.2

/-- **Consecutive cuts of the chain belong to one bundle** (`chain-consecutive`), p. 295: they neighbor
each other, and `R_{i-1}` and `R_i` belong to `S(X_i) ∪ {R_i}`. The second part of the conclusion is the
identity `S(X_i) ∪ {R_i} = S(X̄_{i-1}) ∪ {R_{i-1}}`, whose second expression the translation adds. -/
theorem IsParallelSystem.chain_consecutive (h : IsParallelSystem 𝓛) {v₁ v₂ : V} {X Y : Set V}
    (hX : X ∈ chain 𝓛 v₁ v₂) (hY : Y ∈ chain 𝓛 v₁ v₂) (hXY : X ⊂ Y)
    (hcons : ∀ Z ∈ chain 𝓛 v₁ v₂, X ⊆ Z → Z ⊆ Y → Z = X ∨ Z = Y) :
    Neighboring 𝓛 X Y ∧ branches 𝓛 Y = branches 𝓛 Xᶜ := by
  have hn : Neighboring 𝓛 X Y := (h.neighboring_iff hX.1 hY.1 hXY).2 fun Z hZ hXZ hZY =>
    hcons Z ⟨hZ, hXZ hX.2.1, fun hv => hY.2.2 (hZY hv)⟩ hXZ hZY
  exact ⟨hn, (h.branches_eq_of_mem hY.1 (Or.inr ⟨hXY, hn.symm⟩)).symm⟩

/-- **The ends of the chain** (`chain-ends`), p. 295: `v₁` is attributed to the bundle of the least set of
the chain, and `v₂` to that of the complement of the greatest. -/
theorem IsParallelSystem.chain_ends (h : IsParallelSystem 𝓛) {v₁ v₂ : V} {X Y : Set V}
    (hX : X ∈ chain 𝓛 v₁ v₂) (hXmin : ∀ Z ∈ chain 𝓛 v₁ v₂, X ⊆ Z)
    (hY : Y ∈ chain 𝓛 v₁ v₂) (hYmax : ∀ Z ∈ chain 𝓛 v₁ v₂, Z ⊆ Y) :
    Attributed (branches 𝓛 X) v₁ ∧ Attributed (branches 𝓛 Yᶜ) v₂ := by
  constructor
  · rintro Z (rfl | ⟨hZX, hn⟩) hv
    · exact hv hX.2.1
    · exact hZX.not_subset (hXmin Z ⟨hn.2.1, hv, fun hv₂ => hX.2.2 (hZX.subset hv₂)⟩)
  · rintro Z (rfl | ⟨hZY, hn⟩) hv
    · exact hY.2.2 (by simpa using hv)
    · have hYZ : Y ⊆ Zᶜ := Set.subset_compl_comm.1 hZY.subset
      have := hYmax Zᶜ ⟨h.compl_mem Z hn.2.1, hYZ hY.2.1, fun h => h hv⟩
      exact hZY.not_subset (Set.compl_subset_comm.1 this)

end Dinitz1976
