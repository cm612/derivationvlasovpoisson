module

public import RieszChaos.ProofsB.ZeroSub.ZsrKernel

/-! # Operator norm controlled by the weighted Hilbert–Schmidt majorant -/
@[expose] public section

open MeasureTheory Filter
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos.Proofs

/-- Apply Cauchy–Schwarz to each row and then take the second norm.
The product majorant has Hilbert–Schmidt norm (A‖w‖₂²). -/
theorem zsr_generator_norm_le {μ : Measure Phase} [IsProbabilityMeasure μ]
    {K : ℝ → Phase → Phase → ℝ} (hK : GlobalKernel μ K)
    {G : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} {r : ℝ}
    (hrep : RepresentsIntegralOperator (K r) G)
    {w : Phase → ℝ} (hw : MemLp w 2 μ) (hw0 : ∀ z, 0 ≤ w z)
    {A W : ℝ} (hA : 0 ≤ A) (hW : 0 ≤ W) (hWb : ‖hw.toLp w‖ ≤ W)
    (hb : ∀ r z y, |K r z y| ≤ A * w z * w y) :
    ‖G‖ ≤ A * W ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun u => ?_)
  let c := A * W * ‖u‖
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hn := Lp.norm_le_norm_of_ae_le (f := G u) (g := c • hw.toLp w) ?_
  · refine hn.trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
    calc
      _ ≤ c * W := mul_le_mul_of_nonneg_left hWb hc
      _ = _ := by dsimp [c]; ring
  · filter_upwards [hrep u, Lp.coeFn_smul c (hw.toLp w), hw.coeFn_toLp] with z hz h1 h2
    rw [hz, ← kp_inner_sec hK r z u, h1]
    change ‖inner ℝ (kpSec hK r z) u‖ ≤ ‖c * (hw.toLp w) z‖
    rw [h2, Real.norm_of_nonneg (mul_nonneg hc (hw0 z)), Real.norm_eq_abs]
    have hsec := ((zsr_sections_le hK hw hw0 hA hb r z).1).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWb hA) (hw0 z))
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right hsec (norm_nonneg u)).trans_eq (by dsimp [c]; ring))

#print axioms zsr_generator_norm_le

end RieszChaos.ProofsB
