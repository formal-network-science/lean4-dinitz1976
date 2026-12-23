module

public import Dinitz1976.Structural.Main

/-! # Section 6: the p-cuts and the t-cuts of the structural graph

The map `φ` of the main result brings the p-cuts of the structural graph `Γ` onto those of `G`, and its
t-cuts onto those of `G` (p. 303 of the Russian original, whose Section 6 the translation lacks). -/

@[expose] public section

namespace Dinitz1976

universe u v

variable {V : Type u} {E : Type v} [Finite V] [Finite E] {G : WeightedGraph V E}

/-- **`φ*` brings the p-cuts onto the p-cuts and the t-cuts onto the t-cuts** (`phi-pt`), p. 303:
`φ*(M_p(Γ)) = M_p(G)` and `φ*(M_t(Γ)) = M_t(G)`. The original notes that `φ` preserves the parallelism
and the transversality of the minimum cuts, and gives no argument. The cuts that `φ*` makes of two
parallel cuts are parallel, since `φ` brings no vertex into an empty corner. Each corner of two
transversal proper cuts of a plant is the side of a proper cut, which `φ*` brings to a minimum cut, so
that the corners of the two cuts that `φ*` makes are nonempty (`IsPlant.transversal_preimage`). This
holds for any map with property (b) of the main result (`IsPlant.image_pullCut_pCuts_tCuts`). -/
theorem gammaOf_pCuts_tCuts (hG : G.Connected) (hw : G.Positive) :
    pullCut (gammaPhi hG hw) '' (cPlant (gammaOf G) G.minWeight).pCuts = G.pCuts ∧
      pullCut (gammaPhi hG hw) '' (cPlant (gammaOf G) G.minWeight).tCuts = G.tCuts :=
  (gammaOf_isPlant hG hw).image_pullCut_pCuts_tCuts hG hw (gammaOf_represents hG hw).2

end Dinitz1976
