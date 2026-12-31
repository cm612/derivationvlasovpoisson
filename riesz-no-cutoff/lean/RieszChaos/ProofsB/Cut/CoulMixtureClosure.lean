module

public import RieszChaos.ProofsB.Cut.CoulMixtureOuter

@[expose] public section
namespace RieszChaos.ProofsB

open Filter Set

theorem cut_coul_family_of_midpoint_trial (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) (ha : ∀ N, D.a N = velocityScore (D.F N))
    (hα : D.α = 2) (hr : D.row = scalesRowCoulomb)
    (hcent : cut_mix_centring_at D)
    (hScore : ∀ ε : ℝ, 0 < ε → ∃ L ≥ 0, ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Icc 0 D.T, ∀ z, ‖D.a N s z‖ ≤ L*(N:ℝ)^ε)
    (hmid : cut_coul_mixture_midpoint) (h8a : cut_E8a) (h8b : cut_E8b) :
    cut_coulomb_family_at D.T D.F D.S := by
  obtain ⟨P,hP⟩ := hmid D hα hr hm ha
  obtain ⟨U,hU⟩ := cut_coul_mixture_small D hm ha hα hr hcent h8a h8b
  exact cut_coul_mixture_assemble D hm hP hU (cut_coul_mixture_outer_of_score D hm hcent ha hScore)
    (cut_coul_mixture_bare_integrable D hm hcent ha)

end RieszChaos.ProofsB
