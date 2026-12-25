module
public import ChaosF.Setting.Scales
public import Mathlib.Tactic

@[expose] public section
namespace ChaosF.Proofs

/-- With a fixed extra confidence five, the polynomial time fraction
(N^{-4}) does not consume any of the requested confidence. -/
theorem cur_receiver_confidence {N : ℕ} (hN : 2≤N) (a : ℝ)
    (hlog : Real.log (6*(N:ℝ))≤likelihoodScale N) :
    6*(N:ℝ)*Real.exp (-(a+5)*likelihoodScale N)≤
      (N:ℝ)^(-(4:ℝ))*Real.exp (-a*likelihoodScale N) := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hlog' : Real.log (N:ℝ)≤likelihoodScale N :=
    (Real.log_le_log hn (by linarith)).trans hlog
  have h₁ : 6*(N:ℝ)≤Real.exp (likelihoodScale N) := by
    have H := Real.exp_le_exp.mpr hlog
    rwa [Real.exp_log (by positivity)] at H
  calc
    _ ≤ Real.exp (likelihoodScale N)*Real.exp (-(a+5)*likelihoodScale N) :=
      mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le
    _ = Real.exp (-4*likelihoodScale N)*Real.exp (-a*likelihoodScale N) := by rw [←Real.exp_add,←Real.exp_add]; congr 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr (show -4*likelihoodScale N≤ -4*Real.log (N:ℝ) by linarith)).trans_eq
      (by rw [Real.rpow_def_of_pos hn]; congr 1; ring)) (Real.exp_pos _).le

end ChaosF.Proofs
