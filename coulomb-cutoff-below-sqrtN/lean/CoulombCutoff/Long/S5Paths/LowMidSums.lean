module

public import CoulombCutoff.Long.S5Paths.Defs
public import CoulombCutoff.Long.S5Paths.LowMidArithmetic

/-! The exact rev3 §5.2 mid-speed sum statements, separated from the probabilistic
tube estimates. The original `LowMid` module re-exports these declarations. -/

@[expose] public section

namespace CoulombCutoff

/-- The sum over dyadic speeds: for `β ≤ 67/120`,
`∑_W (η²/W)(N η² W⁴ + log N) ≤ C η (L^{-0.015} + L^{-δ} log N)` over `W_k = L^{-4.73} 2^{-k}`,
`W_k ≥ L^δ η`, using `N η³ ≤ L^{14.175}` (rev3 L1665-1668; B.5.6). -/
theorem low_mid_sum : ∃ C : ℝ, ∀ β ∈ Set.Icc (1 / 2 : ℝ) (67 / 120), ∀ N : ℕ, 2 ≤ N →
    ∑ k ∈ Finset.range ⌈Real.logb 2 (lScale N ^ (-(4.73 : ℝ)) /
        (lScale N ^ deltaPath * etaScale β N))⌉₊,
      (etaScale β N ^ 2 / (lScale N ^ (-(4.73 : ℝ)) / 2 ^ k)) *
        (N * etaScale β N ^ 2 * (lScale N ^ (-(4.73 : ℝ)) / 2 ^ k) ^ 4 + Real.log N) ≤
      C * etaScale β N * (lScale N ^ (-(0.015 : ℝ)) + lScale N ^ (-deltaPath) * Real.log N) := by
  refine ⟨2, ?_⟩
  intro β hβ N hN
  exact lowMid_descending_scaled hN (by linarith [hβ.2])

/-- The sum over dyadic speeds in the extended range (rev3 L1957-1959: `4.73` replaced by `4.77`,
`N η³ ≤ L^{14.28}`): for `67/120 < β ≤ 14/25`,
`∑_W (η²/W)(N η² W⁴ + log N) ≤ C η (L^{-0.03} + L^{-δ} log N)` over `W_k = L^{-4.77} 2^{-k}`,
`W_k ≥ L^δ η` (B.5.6). -/
theorem low_mid_sum_ext : ∃ C : ℝ, ∀ β ∈ Set.Ioc (67 / 120 : ℝ) (14 / 25), ∀ N : ℕ, 2 ≤ N →
    ∑ k ∈ Finset.range ⌈Real.logb 2 (lScale N ^ (-(4.77 : ℝ)) /
        (lScale N ^ deltaPath * etaScale β N))⌉₊,
      (etaScale β N ^ 2 / (lScale N ^ (-(4.77 : ℝ)) / 2 ^ k)) *
        (N * etaScale β N ^ 2 * (lScale N ^ (-(4.77 : ℝ)) / 2 ^ k) ^ 4 + Real.log N) ≤
      C * etaScale β N * (lScale N ^ (-(0.03 : ℝ)) + lScale N ^ (-deltaPath) * Real.log N) := by
  refine ⟨2, ?_⟩
  intro β hβ N hN
  exact lowMid_descending_scaled hN (by linarith [hβ.2])

end CoulombCutoff
