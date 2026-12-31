module

public import RieszChaos.ProofsB.Cut.CoulMixtureClosure
public import RieszChaos.ProofsB.Cut.MixGrowth
public import RieszChaos.ProofsB.Cut.MixSliceData
public import RieszChaos.ProofsB.Cut.MixTrial

@[expose] public section
namespace RieszChaos.ProofsB

open Filter Set

/-- The family-law midpoint estimates are the remaining Coulomb input
for the independently transported mixture. -/
theorem cut_E8c_mixture_of_midpoint (hmid : cut_coul_mixture_midpoint)
    (h8a : cut_E8a) (h8b : cut_E8b) : cut_E8c_mixture := by
  intro T F hT g Φ hm hΦ S hS
  obtain ⟨χ,hχ⟩ := exists_smoothCutoff
  have hα : IsRieszExponent (2:ℝ) := by constructor <;> norm_num
  obtain ⟨D,hDα,hDT,_,_,hDF,_,hDr,hDS,hm,ha⟩ :=
    cut_mix_trial hα hT hm hΦ hχ (row := scalesRowCoulomb) (Or.inr rfl)
      (by norm_num [scalesRowCoulomb]) hS
  have hScore : ∀ ε : ℝ, 0 < ε → ∃ L ≥ 0, ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Icc 0 D.T, ∀ z, ‖D.a N s z‖ ≤ L*(N:ℝ)^ε := by
    intro ε hε
    obtain ⟨L,hL,H⟩ := cut_mix_score_growth D hm ha hε
    exact ⟨L,hL,H.mono fun _ H s hs => (H s (profileTimeInterval_subset hs)).1⟩
  simpa only [hDT,hDF,hDS] using cut_coul_family_of_midpoint_trial D hm ha hDα hDr
    (cut_mix_centring D hm) hScore hmid h8a h8b

theorem cut_E8c_of_family_midpoint (hmid : cut_coul_mixture_midpoint)
    (h8a : cut_E8a) (h8b : cut_E8b) : cut_E8c :=
  cut_E8c_of_mixture (cut_E8c_mixture_of_midpoint hmid h8a h8b) h8a h8b

end RieszChaos.ProofsB
