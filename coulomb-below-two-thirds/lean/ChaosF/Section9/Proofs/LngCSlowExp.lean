module

public import ChaosF.Section9.Proofs.LngCSlowSource

/-! # The exponentially small term in the slow-source bound -/

@[expose] public section

namespace ChaosF.Proofs

lemma lngC_slow_exp {N : ℕ} (hN : 2 ≤ N) {ε U a : ℝ} (hε : (N : ℝ)⁻¹ ≤ ε)
    (hU : 0 < U) (hU1 : U ≤ 1) (ha : 0 < a) (ha1 : a ≤ 1) :
    U * (Real.exp (-(100 * logScale N)) / ε) ≤ 1/a := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog : Real.log (N : ℝ) ≤ logScale N :=
    Real.log_le_log hn (by linarith)
  have hexp : Real.exp (-(100 * logScale N)) ≤ (N : ℝ)⁻¹ := by
    rw [← Real.exp_log hn, ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    have hlog₀ : 0 ≤ logScale N := Real.log_nonneg (show 1 ≤ 2 * (N : ℝ) by
      have hn₂ : (2 : ℝ) ≤ N := by exact_mod_cast hN
      linarith)
    linarith
  have hε₀ : 0 < ε := (inv_pos.mpr hn).trans_le hε
  have hdiv : Real.exp (-(100 * logScale N)) / ε ≤ 1 :=
    (div_le_one hε₀).mpr (hexp.trans hε)
  calc
    _ ≤ U * 1 := mul_le_mul_of_nonneg_left hdiv hU.le
    _ ≤ 1 := by simpa only [mul_one] using hU1
    _ ≤ _ := (le_div_iff₀ ha).mpr (by simpa only [one_mul] using ha1)

end ChaosF.Proofs
