module

public import RieszChaos.ProofsB.Cut.SwcMixE3
public import RieszChaos.ProofsB.Cut.SwcOrdinaryE3

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter

/-- The mixture cases of E3 follow from the good-event rate and the uniform
small-power bound for the mixture score. -/
theorem cut_swc_mixture_of_bounds (hg : ∀ D, cut_mix_good_at D)
    (hscore : ∀ D : CutTrial, CutMixture D.α D.T D.g D.flow.Φ D.F →
      (∀ N, D.a N = velocityScore (D.F N)) →
      ∀ ε : ℝ, 0 < ε → ∃ L ≥ 0, ∀ᶠ N : ℕ in atTop,
        ∀ t ∈ profileTimeInterval D.T, ∀ z, ‖D.a N t z‖ ≤ L*(N:ℝ)^ε) :
    cut_forest_mixture cut_swc_at :=
  fun D hm ha => cut_swc_mix_E3 D hm (hg D) (hscore D hm ha)

end RieszChaos.ProofsB
