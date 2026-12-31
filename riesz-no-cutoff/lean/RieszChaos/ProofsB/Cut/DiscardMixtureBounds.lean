module

public import RieszChaos.ProofsB.Cut.DiscardMixtureMean
public import RieszChaos.ProofsB.Cut.DiscardMixtureCases
public import RieszChaos.ProofsB.Cut.DiscardSliceCentring
public import RieszChaos.ProofsB.Cut.MixEnvelope
public import RieszChaos.ProofsB.Cut.MixPower

@[expose] public section
namespace RieszChaos.ProofsB

open Filter Set MeasureTheory
open scoped InnerProductSpace ENNReal

/-- The phase derivative ratios required for the score and the velocity
integration by parts use the transported sampling density. -/
def cut_mixture_density_ratios (D : CutTrial) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ N : ℕ in atTop, ∀ t ∈ profileTimeInterval D.T,
    ContDiff ℝ 2 (D.F N t) ∧ (∀ z, 0 < D.F N t z) ∧
    (∀ z, ‖fderiv ℝ (D.F N t) z‖ ≤ (A*(N:ℝ)^(ε/2))*D.F N t z) ∧
    (∀ z, ‖iteratedFDeriv ℝ 2 (D.F N t) z‖ ≤ (A*(N:ℝ)^(ε/2))*D.F N t z)

theorem cut_discard_mixture_of_ratios
    (h : ∀ D : CutTrial, CutMixture D.α D.T D.g D.flow.Φ D.F →
      cut_mixture_density_ratios D) : cut_discard_mixture := by
  intro D hm ha
  obtain ⟨C,hC,hW⟩ := cut_mix_chart_weight D hm
  rcases ha with ha | ⟨_,ha⟩
  swap
  · refine cut_discard_at_of_inputs D (cut_discard_score_inputs_of_mean D hC hW ?_
      (cut_discard_mixture_mean D hm ?_))
    · intro η hη
      obtain ⟨L,hL,H⟩ := cut_mix_phase_growth_small ha hη
      refine ⟨L,L,hL,hL,?_⟩
      filter_upwards [H] with N H
      intro s hs
      have ⟨hb,hl⟩ := H s (profileTimeInterval_subset hs)
      exact ⟨hb,cut_mix_phase_of_norm (by positivity) hl⟩
    · intro η hη
      obtain ⟨L,hL,H⟩ := ha.jets 1 hη
      refine ⟨L,hL,?_⟩
      filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
      intro s hs
      obtain ⟨hc,hj⟩ := H N hN s (profileTimeInterval_subset hs)
      exact ⟨hc.continuous.measurable,fun z => by
        simpa only [norm_iteratedFDeriv_zero] using hj 0 (by omega) z⟩
  refine cut_discard_at_of_inputs D
    (cut_discard_score_inputs_of_bounds D hC hW ?_ ?_)
  · intro η hη
    obtain ⟨A,hA,H⟩ := h D hm η hη
    obtain ⟨L,hL,H⟩ := cut_mix_score_of_power_deriv D ha hη hA H
    refine ⟨L,L,hL,hL,?_⟩
    filter_upwards [H] with N H
    intro s hs
    have ⟨hb,hl⟩ := H s (profileTimeInterval_subset hs)
    exact ⟨hb,cut_mix_phase_of_norm (by positivity) hl⟩
  · obtain ⟨A,hA,H⟩ := h D hm 1 (by norm_num)
    obtain ⟨B,hB,hdec⟩ := cut_mix_density_bracket D hm 8
    filter_upwards [H] with N H
    intro s hs G hGm hG
    let M := A*(N:ℝ)^((1:ℝ)/2)
    have hM : 0 ≤ M := by unfold M; positivity
    have ht := profileTimeInterval_subset hs
    have ⟨hcd,hpos,hd,_⟩ := H s ht
    have hF (z : Phase) : ‖D.F N s z‖ ≤ B * japaneseBracket z^(-(8:ℝ)) := by
      rw [Real.norm_of_nonneg (hpos z).le]
      exact (hdec N s ht z).2
    have hD (z : Phase) : ‖fderiv ℝ (D.F N s) z‖ ≤ (M*B) * japaneseBracket z^(-(8:ℝ)) := calc
      _ ≤ M*D.F N s z := hd z
      _ ≤ M*(B*japaneseBracket z^(-(8:ℝ))) := mul_le_mul_of_nonneg_left (hdec N s ht z).2 hM
      _ = _ := by ring
    rw [ha N]
    exact cut_velocity_centring_of_slice hcd hpos hB (mul_nonneg hM hB) hF hD hGm hG

end RieszChaos.ProofsB
