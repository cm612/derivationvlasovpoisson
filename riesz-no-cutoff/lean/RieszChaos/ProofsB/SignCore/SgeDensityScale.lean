module

public import RieszChaos.ProofsB.SignCore.SgeBracket

/-! # One scaling factor for each derivative in a varied mark -/
@[expose] public section

namespace RieszChaos.ProofsB

theorem sge_density_unscale_bound {row : ScalesRow} (hr : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) (z : Phase) :
    ‖unscalePhase (signBPrime row N) (signH row N) z‖ ≤
      (signBPrime row N / signH row N) * ‖z‖ := by
  have hb := signBPrime_pos' row hN
  have hh := signH_pos' row hN
  have hh₁ := signH_le_one' row hr hN
  have hd : signBPrime row N ≤ signBPrime row N / signH row N := by
    apply (le_div_iff₀ hh).2
    exact mul_le_of_le_one_right hb.le hh₁
  simp only [unscalePhase, Prod.norm_def, norm_smul, Real.norm_eq_abs,
    abs_of_pos hb, abs_of_pos (div_pos hb hh)]
  apply max_le
  · exact (mul_le_mul_of_nonneg_right hd (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (div_nonneg hb.le hh.le))
  · exact mul_le_mul_of_nonneg_left (le_max_right _ _) (div_nonneg hb.le hh.le)

#print axioms sge_density_unscale_bound

end RieszChaos.ProofsB
