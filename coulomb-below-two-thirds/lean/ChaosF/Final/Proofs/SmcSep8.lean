module

public import ChaosF.Final.Proofs.SmcSep7

/-! # Part F, `smc_sep_compl`: the real inequalities of the union bound.

With `p = N^(100315 eta)`: `p^m exp(κp - b p^2) <= m! exp((2+κ)^2/(4b)) exp(-p)` and `N^k <= p^n` (uniform in `N`), which give
`N C_s e^{-c_s p^2} + C_l e^{-c_l p} + N^2 K0 r^3 W e^{C_l p} <= C e^{-min(1,c_l) p}`. -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Filter
open scoped ENNReal

lemma smc_lemA (m : ℕ) (κ b : ℝ) (hb : 0 < b) (p : ℝ) (hp : 0 ≤ p) :
    p ^ m * Real.exp (κ * p - b * p ^ 2) ≤
      (m.factorial : ℝ) * Real.exp ((2 + κ) ^ 2 / (4 * b)) * Real.exp (-p) := by
  have h1 : p ^ m ≤ Real.exp p * (m.factorial : ℝ) := by
    have := Real.pow_div_factorial_le_exp (x := p) hp m
    rwa [div_le_iff₀ (by exact_mod_cast Nat.factorial_pos m)] at this
  have hq : (2 + κ) * p - b * p ^ 2 ≤ (2 + κ) ^ 2 / (4 * b) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (2 + κ - 2 * b * p)]
  have hf : (0 : ℝ) ≤ (m.factorial : ℝ) := by positivity
  calc p ^ m * Real.exp (κ * p - b * p ^ 2)
      ≤ (Real.exp p * (m.factorial : ℝ)) * Real.exp (κ * p - b * p ^ 2) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = (m.factorial : ℝ) * Real.exp (p + (κ * p - b * p ^ 2)) := by rw [Real.exp_add]; ring
    _ ≤ (m.factorial : ℝ) * Real.exp ((2 + κ) ^ 2 / (4 * b) + -p) := by
        apply mul_le_mul_of_nonneg_left _ hf
        apply Real.exp_le_exp.2
        linarith
    _ = (m.factorial : ℝ) * Real.exp ((2 + κ) ^ 2 / (4 * b)) * Real.exp (-p) := by
        rw [Real.exp_add]; ring

lemma smc_p_one (N : ℕ) (hN : 2 ≤ N) : 1 ≤ likelihoodScale N := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  exact Real.one_le_rpow hN1 (by unfold eta; norm_num)

lemma smc_natpow (k : ℕ) : ∃ n : ℕ, ∀ N : ℕ, 2 ≤ N → (N : ℝ) ^ k ≤ (likelihoodScale N) ^ n := by
  have ha : 0 < 100315 * eta := by unfold eta; norm_num
  refine ⟨⌈(k : ℝ) / (100315 * eta)⌉₊, fun N hN => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hNnn : (0 : ℝ) ≤ N := by linarith
  have hp1 : 1 ≤ likelihoodScale N := smc_p_one N hN
  have hp0 : 0 ≤ likelihoodScale N := by linarith
  have hpa : (likelihoodScale N) ^ ((100315 * eta)⁻¹) = (N : ℝ) := by
    unfold likelihoodScale
    rw [← Real.rpow_mul hNnn, mul_inv_cancel₀ ha.ne', Real.rpow_one]
  have e1 : (likelihoodScale N) ^ ((100315 * eta)⁻¹ * (k : ℝ)) = (N : ℝ) ^ k := by
    rw [Real.rpow_mul hp0, hpa, Real.rpow_natCast]
  have hle : (100315 * eta)⁻¹ * (k : ℝ) ≤ (⌈(k : ℝ) / (100315 * eta)⌉₊ : ℝ) := by
    calc (100315 * eta)⁻¹ * (k : ℝ) = (k : ℝ) / (100315 * eta) := (div_eq_inv_mul _ _).symm
      _ ≤ _ := Nat.le_ceil _
  calc (N : ℝ) ^ k = (likelihoodScale N) ^ ((100315 * eta)⁻¹ * (k : ℝ)) := e1.symm
    _ ≤ (likelihoodScale N) ^ ((⌈(k : ℝ) / (100315 * eta)⌉₊ : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hp1 hle
    _ = (likelihoodScale N) ^ ⌈(k : ℝ) / (100315 * eta)⌉₊ := Real.rpow_natCast _ _

end ChaosF
