module

public import RieszChaos.ProofsB.Cut.CoulMixtureSmallWitness
public import RieszChaos.ProofsB.Cut.CoulMixtureOuter

@[expose] public section
namespace RieszChaos.ProofsB

open Filter Set

theorem cut_coul_family_of_midpoint_trial (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) (ha : cut_mix_symbol D)
    (hα : D.α = 2) (hr : D.row = scalesRowCoulomb)
    (hScore : ∀ ε : ℝ, 0 < ε → ∃ L ≥ 0, ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Icc 0 D.T, ∀ z, ‖D.a N s z‖ ≤ L*(N:ℝ)^ε)
    (hmid : cut_coul_mixture_midpoint) (h8a : cut_E8a) (h8b : cut_E8b) :
    cut_coulomb_symbol_family_at D := by
  obtain ⟨P,hP⟩ := hmid D hα hr hm ha
  obtain ⟨U,hU⟩ := cut_coul_mixture_small_witness D hr h8a h8b
  exact cut_coul_mixture_assemble D hm ha hα hr hP hU (cut_coul_mixture_outer_of_score D hm ha hScore)

end RieszChaos.ProofsB
