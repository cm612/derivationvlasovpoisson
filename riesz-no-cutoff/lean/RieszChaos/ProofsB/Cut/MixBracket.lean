module

public import RieszChaos.ProofsB.Cut.MixEnvelope

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set Filter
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

end RieszChaos.ProofsB
