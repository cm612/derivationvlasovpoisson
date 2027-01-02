module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Pointwise algebra for the sharp weight error
-/

@[expose] public section

namespace VPFPChaos.Tracking.H1Sharp

/-- Young in the form used for the `∇ log w` cross term: `a ℓ J ≤ (q/2) J² + a² ℓ²/(2q)`. -/
lemma trkH1s_young_cross (q a ℓ J : ℝ) (hq : 0 < q) :
    a * ℓ * J ≤ q / 2 * J ^ 2 + a ^ 2 * ℓ ^ 2 / (2 * q) := by
  have h : 0 ≤ (a * ℓ - q * J) ^ 2 / (2 * q) := div_nonneg (sq_nonneg _) (by linarith)
  have e : (a * ℓ - q * J) ^ 2 / (2 * q) = a ^ 2 * ℓ ^ 2 / (2 * q) - a * ℓ * J + q / 2 * J ^ 2 := by
    field_simp
    ring
  linarith

/-- Completing the square for the diffusion/flux pair: `-c H² + c H J ≤ c J²/(4σ)`. -/
lemma trkH1s_complete_square (c σ H J : ℝ) (hc : 0 ≤ c) (hσ : 0 < σ) :
    -(σ * c * H ^ 2) + c * H * J ≤ c * J ^ 2 / (4 * σ) := by
  have h : 0 ≤ c * (2 * σ * H - J) ^ 2 / (4 * σ) := div_nonneg (mul_nonneg hc (sq_nonneg _)) (by linarith)
  have e : c * (2 * σ * H - J) ^ 2 / (4 * σ) = c * σ * H ^ 2 - c * H * J + c * J ^ 2 / (4 * σ) := by
    field_simp
    ring
  linarith

end VPFPChaos.Tracking.H1Sharp
