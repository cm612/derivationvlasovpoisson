module

public import RieszChaos.ProofsB.Cut.DiscardMixtureCases
public import RieszChaos.ProofsB.Cut.DiscardSliceCentring
public import RieszChaos.ProofsB.Cut.MixEnvelope
public import RieszChaos.ProofsB.Cut.MixPower

@[expose] public section
namespace RieszChaos.ProofsB

open Filter Set MeasureTheory
open scoped InnerProductSpace ENNReal

theorem cut_mix_density_bracket (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) (k : ℕ) :
    ∃ C ≥ 0, ∀ N t, t ∈ profileTimeInterval D.T → ∀ z,
      0 ≤ D.F N t z ∧ D.F N t z ≤ C * japaneseBracket z^(-(k:ℝ)) := by
  obtain ⟨B,hB,H⟩ := cut_mix_density_decay D hm k
  refine ⟨B * (2:ℝ)^k,by positivity,?_⟩
  intro N t ht z
  obtain ⟨hp,hBz⟩ := H N t ht z
  have hJ : japaneseBracket z ≤ 2*(1+‖z‖) := by
    rw [← sq_le_sq₀ (japaneseBracket_pos z).le (by positivity),japaneseBracket_sq]
    have hx : ‖z.1‖ ≤ ‖z‖ := norm_fst_le z
    have hy : ‖z.2‖ ≤ ‖z‖ := norm_snd_le z
    change 1 + (‖z.1‖^2 + ‖z.2‖^2) ≤ _
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hx 2,
      pow_le_pow_left₀ (norm_nonneg _) hy 2,norm_nonneg z,sq_nonneg ‖z‖]
  refine ⟨hp,?_⟩
  rw [Real.rpow_neg (japaneseBracket_pos z).le,Real.rpow_natCast,← div_eq_mul_inv]
  apply (le_div_iff₀ (pow_pos (japaneseBracket_pos z) _)).2
  calc
    _ ≤ D.F N t z * (2*(1+‖z‖))^k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (japaneseBracket_pos z).le hJ _) hp
    _ = (D.F N t z * (1+‖z‖)^k)*(2:ℝ)^k := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hBz (by positivity)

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
