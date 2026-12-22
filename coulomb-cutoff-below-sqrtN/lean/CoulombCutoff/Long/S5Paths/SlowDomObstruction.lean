module

public import CoulombCutoff.Long.S5Paths.SlowPartners
public import CoulombCutoff.Long.S5Paths.Exponents

@[expose] public section

namespace CoulombCutoff

open Classical

/-- If the far term is switched off, the kernel is bounded by its very-slow cap,
regardless of the reference flow and the comparison constant. This is a kernel
bound, not a negation of the deterministic impulse statement. -/
theorem slowKernel_le_cap {φ : ℝ → ℝ → Phase → Phase} {β : ℝ} {N : ℕ}
    {a J H V S b Ck : ℝ} (hfar : b < H * etaScale β N) (hS : 0 < S)
    (z z' : Phase) :
    slowKernel φ β N a J H V S b Ck z z' ≤ etaScale β N ^ 2 / S := by
  have hnot : ¬ H * etaScale β N ≤ b := not_le.mpr hfar
  unfold slowKernel
  simp only [hnot, false_and, ite_false, intervalIntegral.integral_zero, mul_zero, zero_add]
  split_ifs
  · calc
      _ ≤ etaScale β N ^ 2 * (1 / S) :=
        mul_le_mul_of_nonneg_left
          (one_div_le_one_div_of_le hS (le_max_left _ _)) (by positivity)
      _ = _ := by ring
  · rw [mul_zero]
    exact div_nonneg (sq_nonneg _) hS.le

/-- The precise cap in the global-scale counterexample candidate at β = 1/2.
The fastest possible kernel cap is o(η) on this scale, independently of
the marks, the comparison constant, and the Vlasov reference flow. -/
theorem slowKernel_half_global_cap (φ : ℝ → ℝ → Phase → Phase) {N : ℕ}
    (hN : 2 ≤ N) (T Ck : ℝ) (z z' : Phase) :
    let β : ℝ := 1/2
    let U := lScale N ^ (-(4.73 : ℝ))
    slowKernel φ β N 0 T 1 (stdRange.Vcut N 1 U)
      (stdRange.Sslow β N 1 U) (stdRange.bsc N) Ck z z' ≤
      etaScale β N * lScale N ^ (-(0.726 : ℝ)) := by
  dsimp only
  let L := lScale N
  let η := etaScale (1/2) N
  let U := L ^ (-(4.73 : ℝ))
  have hL := one_lt_lScale hN
  have hL0 : 0 < L := by linarith
  have hη : η = L ^ (-(10.5 : ℝ)) := by
    unfold η L
    rw [etaScale_eq (1/2) (show 0 < N by omega)]
    norm_num [QExp]
  have hη0 : 0 < η := by rw [hη]; positivity
  have hU : U ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL.le (by norm_num)
  have ht : stdRange.theta N 1 U = (0.725 : ℝ) := by
    unfold PathRange.theta hExpo PathRange.zStar U L
    rw [Real.logb_one, one_mul, min_eq_left hU,
      Real.logb_rpow hL0 hL.ne']
    norm_num [stdRange]
  have hS : stdRange.Sslow (1/2) N 1 U = η * L ^ (0.726 : ℝ) := by
    unfold PathRange.Sslow
    rw [ht]
    congr 1 <;> norm_num [deltaPath, L]
  have hpow : 0 < L ^ (0.726 : ℝ) := Real.rpow_pos_of_pos hL0 _
  have hS0 : 0 < stdRange.Sslow (1/2) N 1 U := by
    rw [hS]; positivity
  have hfar : stdRange.bsc N < 1 * η := by
    rw [one_mul, hη]
    change L ^ (-(12.5 : ℝ)) < L ^ (-(10.5 : ℝ))
    exact Real.rpow_lt_rpow_of_exponent_lt hL (by norm_num)
  refine (slowKernel_le_cap hfar hS0 z z').trans_eq ?_
  rw [hS, Real.rpow_neg hL0.le]
  change η^2 / (η * L ^ (0.726 : ℝ)) = η * (L ^ (0.726 : ℝ))⁻¹
  field_simp [hη0.ne', hpow.ne']

end CoulombCutoff
