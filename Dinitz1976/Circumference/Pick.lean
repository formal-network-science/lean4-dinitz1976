module

public import Dinitz1976.Circumference.CutParts
public import Dinitz1976.Circumference.Regular
public import Dinitz1976.Basic.Topology.Instances.AddCircle
public import ContinuumTheory.TopologicalGraph.Classes

/-! # Section 7: the theorem on circumference disposition for a plant

Pp. 305-306 of the original. The boundary polygon `M` of the region `Ω` is mapped homeomorphically onto
a circle `O`; each vertex of the plant `Γ` is represented on `O`, perhaps by several points, of which one
is kept. This gives a one-to-one map of the vertices of `Γ` to points of `O`, the one that the theorem
needs: a proper cut parts `M`, and so `O`, into two arcs, which carry the points of the vertices of the
two sides.

The points of `M` at a vertex `v` are the ends of the offset segments of the darts of the outer face walk
into `v`. A proper cut parts `M` into two arcs from `p` to `q`, and all the points of `M` at the vertices
of one side lie on one arc (`IsPlant.cut_parts`), so that the kept point can be any of them, as in the
original. Here it is the marked point `markPoint v`, the end of the offset segment of one dart into `v`.
On the circle the images of the two arcs without their ends are connected, so each lies in one of the
two open arcs between the images of `p` and `q`, and as they cover the circle without these two points,
they are these two open arcs. -/

@[expose] public noncomputable section

open Set SimpleGraph SimpleGraph.PlaneDrawing

namespace Dinitz1976

universe u

variable {W : Type u} {Γ : SimpleGraph W}

/-- **The theorem on circumference disposition for a plant** (`pick`), pp. 305-306. The vertices of a
finite plant can be placed at distinct points of a circle so that the two sides of each proper cut are
the vertices on the two open arcs between two points of the circle. The proof takes a regular drawing of
the plant (`IsPlant.exists_isRegular`), its thickened region and boundary polygon `M`, homeomorphic to
the circle (`IsPlant.thick`), and places each vertex at the image of one of its points on `M`, its marked
point; a proper cut parts `M` into two arcs that carry all the points of `M` at the vertices of the two
sides (`IsPlant.cut_parts`), so that the point kept for each vertex is arbitrary, as in the original. -/
theorem IsPlant.circumference [Finite W] (hΓ : IsPlant Γ) (c : ℝ) :
    ∃ P : W → AddCircle (1 : ℝ), Function.Injective P ∧ ∀ S, (cPlant Γ c).IsProperCut S →
      ∃ a b, a ≠ b ∧ P ⁻¹' cIoo a b = S ∧ P ⁻¹' cIoo b a = Sᶜ := by
  rcases subsingleton_or_nontrivial W with hW | hW
  · -- A plant with one vertex has no proper cut.
    refine ⟨fun _ => 0, Function.injective_of_subsingleton _, fun S hS => ?_⟩
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := WeightedGraph.IsProperCut.nonempty ((cPlant_connected c).2 hΓ.1) hS
    exact absurd (Subsingleton.elim x y ▸ hx) hy
  have hG := isPlant_iff_isCactus.1 hΓ
  obtain ⟨D, hD⟩ := hΓ.exists_isRegular
  obtain ⟨T⟩ := hD.nonempty_outerTour hG
  obtain ⟨ε₀, hε₀, hthick⟩ := hΓ.thick hD T
  obtain ⟨hε, -, -, -, -, -, -, ⟨e⟩, -⟩ := hthick (ε₀ / 2) (half_pos hε₀) (half_lt_self hε₀)
  -- The circle onto the polygon `M`.
  set g : AddCircle (1 : ℝ) → ℂ := fun x => (e x : ℂ) with hgdef
  have hg : Topology.IsEmbedding g := Topology.IsEmbedding.subtypeVal.comp e.isEmbedding
  have hgr : range g = D.contour T (ε₀ / 2) := by
    change range (Subtype.val ∘ e) = _
    rw [range_comp, e.range_coe, image_univ, Subtype.range_coe]
  have hgs : ∀ z (hz : z ∈ D.contour T (ε₀ / 2)), g (e.symm ⟨z, hz⟩) = z := fun z hz => by
    simp only [hgdef, Homeomorph.apply_symm_apply]
  -- Each vertex at the point of its marked point.
  let P : W → AddCircle (1 : ℝ) := fun v => e.symm ⟨D.markPoint T (ε₀ / 2) v, hε.markPoint_mem v⟩
  have hgP : ∀ v, g (P v) = D.markPoint T (ε₀ / 2) v := fun v => hgs _ _
  refine ⟨P, fun u v h => hε.markPoint_injective (by rw [← hgP u, ← hgP v, h]), fun S hS => ?_⟩
  obtain ⟨L, Ω₁, Ω₂, M₁, M₂, p, q, -, -, -, -, -, -, -, hM₁, hM₂, -, hMU, -, -, -, -, hck₁, hck₂⟩ :=
    hΓ.cut_parts hD T hε hS
  -- The marked point of a vertex is one of its points on `M`.
  have hmk₁ : ∀ v ∈ S, D.markPoint T (ε₀ / 2) v ∈ M₁ \ {p, q} := fun v hv => by
    obtain ⟨k, rfl, heq⟩ := markPoint_eq_of_exists (ε := ε₀ / 2) (T.exists_snd_eq hG hD v)
    rw [heq]
    exact hck₁ k hv
  have hmk₂ : ∀ v ∉ S, D.markPoint T (ε₀ / 2) v ∈ M₂ \ {p, q} := fun v hv => by
    obtain ⟨k, rfl, heq⟩ := markPoint_eq_of_exists (ε := ε₀ / 2) (T.exists_snd_eq hG hD v)
    rw [heq]
    exact hck₂ k hv
  have hpM : p ∈ D.contour T (ε₀ / 2) := hMU ▸ Or.inl hM₁.left_mem
  have hqM : q ∈ D.contour T (ε₀ / 2) := hMU ▸ Or.inl hM₁.right_mem
  set a := e.symm ⟨p, hpM⟩
  set b := e.symm ⟨q, hqM⟩
  have hga : g a = p := hgs _ _
  have hgb : g b = q := hgs _ _
  have hab : a ≠ b := fun h => hM₁.ne (by rw [← hga, ← hgb, h])
  -- The two arcs without their ends, on the circle.
  have hX : ∀ {N : Set ℂ}, IsArc N p q → N ⊆ D.contour T (ε₀ / 2) →
      IsPreconnected (g ⁻¹' (N \ {p, q})) ∧ g ⁻¹' (N \ {p, q}) ⊆ cIoo a b ∪ cIoo b a := by
    intro N hN hNM
    refine ⟨hg.isInducing.isPreconnected_image.1 ?_, ?_⟩
    · rw [image_preimage_eq_of_subset (sdiff_subset.trans (hNM.trans hgr.symm.subset))]
      exact hN.isPreconnected_diff_pair
    · rw [cIoo_union_cIoo hab]
      rintro x ⟨-, hx⟩ (rfl | rfl)
      · exact hx (Or.inl hga)
      · exact hx (Or.inr hgb)
  obtain ⟨hX₁c, hX₁s⟩ := hX hM₁ (hMU ▸ subset_union_left)
  obtain ⟨hX₂c, hX₂s⟩ := hX hM₂ (hMU ▸ subset_union_right)
  have hcover : cIoo a b ∪ cIoo b a ⊆ g ⁻¹' (M₁ \ {p, q}) ∪ g ⁻¹' (M₂ \ {p, q}) := by
    rw [cIoo_union_cIoo hab]
    intro x hx
    have hxM : g x ∈ M₁ ∪ M₂ := hMU ▸ hgr ▸ mem_range_self x
    have hxpq : g x ∉ ({p, q} : Set ℂ) := by
      rintro (h | h)
      · exact hx (Or.inl (hg.injective (h.trans hga.symm)))
      · exact hx (Or.inr (hg.injective (h.trans hgb.symm)))
    rcases hxM with h | h
    · exact Or.inl ⟨h, hxpq⟩
    · exact Or.inr ⟨h, hxpq⟩
  have hPX₁ : ∀ v ∈ S, P v ∈ g ⁻¹' (M₁ \ {p, q}) := fun v hv => by
    rw [mem_preimage, hgP]
    exact hmk₁ v hv
  have hPX₂ : ∀ v ∉ S, P v ∈ g ⁻¹' (M₂ \ {p, q}) := fun v hv => by
    rw [mem_preimage, hgP]
    exact hmk₂ v hv
  -- Each arc is one of the two open arcs between the images of `p` and `q`.
  have key : ∀ a' b' : AddCircle (1 : ℝ), a' ≠ b' → g ⁻¹' (M₁ \ {p, q}) ⊆ cIoo a' b' →
      g ⁻¹' (M₂ \ {p, q}) ⊆ cIoo b' a' →
        ∃ a b, a ≠ b ∧ P ⁻¹' cIoo a b = S ∧ P ⁻¹' cIoo b a = Sᶜ := by
    intro a' b' hne h₁ h₂
    have hdis := disjoint_cIoo_cIoo a' b'
    refine ⟨a', b', hne, ?_, ?_⟩
    · ext v
      exact ⟨fun hv => by_contra fun hvS => hdis.notMem_of_mem_left hv (h₂ (hPX₂ v hvS)),
        fun hv => h₁ (hPX₁ v hv)⟩
    · ext v
      exact ⟨fun hv hvS => hdis.notMem_of_mem_left (h₁ (hPX₁ v hvS)) hv,
        fun hv => h₂ (hPX₂ v hv)⟩
  have hnot : ∀ a' b' : AddCircle (1 : ℝ), a' ≠ b' → cIoo a' b' ∪ cIoo b' a' ⊆
      g ⁻¹' (M₁ \ {p, q}) ∪ g ⁻¹' (M₂ \ {p, q}) → ¬ (g ⁻¹' (M₁ \ {p, q}) ⊆ cIoo a' b' ∧
        g ⁻¹' (M₂ \ {p, q}) ⊆ cIoo a' b') := by
    rintro a' b' hne hcov ⟨h₁, h₂⟩
    obtain ⟨x, hx⟩ := (AddCircle.isConnected_cIoo hne.symm).nonempty
    have hx' := union_subset h₁ h₂ (hcov (Or.inr hx))
    exact (disjoint_cIoo_cIoo a' b').notMem_of_mem_left hx' hx
  rcases hX₁c.subset_or_subset (AddCircle.isOpen_cIoo a b) (AddCircle.isOpen_cIoo b a) (disjoint_cIoo_cIoo a b) hX₁s
    with h₁ | h₁ <;>
  rcases hX₂c.subset_or_subset (AddCircle.isOpen_cIoo a b) (AddCircle.isOpen_cIoo b a) (disjoint_cIoo_cIoo a b) hX₂s
    with h₂ | h₂
  · exact absurd ⟨h₁, h₂⟩ (hnot a b hab hcover)
  · exact key a b hab h₁ h₂
  · exact key b a hab.symm h₁ h₂
  · exact absurd ⟨h₁, h₂⟩ (hnot b a hab.symm (union_comm (cIoo a b) _ ▸ hcover))

end Dinitz1976
