module
public import RieszChaos.ProofsB.M3.DriftLift
public import RieszChaos.ProofsB.M3.SpatialLift
public import RieszChaos.ProofsB.Cut.SymMidTrial

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set
open scoped ENNReal Interval

theorem cut_sym_drift_factor (α C r h : ℝ) (Φ : ℝ → ℝ → Phase → Phase)
    (s : ℝ) (i j : Phase) :
    mthree_drift_envelope α C r h Φ s i j = C * mthree_drift_envelope α 1 r h Φ s i j := by
  have he (u : ℝ) : varSupGradBound α C r Φ s i j u =
      C * varSupGradBound α 1 r Φ s i j u := by unfold varSupGradBound; ring
  unfold mthree_drift_envelope
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul]
  ring

theorem cut_sym_spatial_factor (α C r h : ℝ) (Φ : ℝ → ℝ → Phase → Phase)
    (s : ℝ) (i j : Phase) :
    mthree_spatial_envelope α C r h Φ s i j = C * mthree_spatial_envelope α 1 r h Φ s i j := by
  unfold mthree_spatial_envelope mthree_spatial_bound
  simp only [one_mul,intervalIntegral.integral_const_mul]

theorem cut_sym_scale_rows {μ : Measure Phase} {F E : Phase → Phase → ℝ}
    {C A r h d : ℝ} (hC : 0 ≤ C) (he : ∀ i j, E i j = C * F i j)
    (hrow : ∀ i,
      (∫⁻ j, ENNReal.ofReal (F i j ^ 2) ∂μ) ≤ ENNReal.ofReal (A ^ 2 * h * r ^ (2 * (-1 + d))) ∧
      (∫⁻ j, ENNReal.ofReal (((2 * (h / r)) * F i j) ^ 2) ∂μ) ≤
        ENNReal.ofReal (A ^ 2 * (h / r) ^ 2 * h * r ^ (2 * (-1 + d))) ∧
      (∫⁻ j, ENNReal.ofReal ((2 * (h / r)) * F j i) ∂μ) ≤ ENNReal.ofReal (A * (h / r) * h * r ^ d)) :
    ∀ i,
      (∫⁻ j, ENNReal.ofReal (E i j ^ 2) ∂μ) ≤ ENNReal.ofReal ((A*C) ^ 2 * h * r ^ (2 * (-1 + d))) ∧
      (∫⁻ j, ENNReal.ofReal (((2 * (h / r)) * E i j) ^ 2) ∂μ) ≤
        ENNReal.ofReal ((A*C) ^ 2 * (h / r) ^ 2 * h * r ^ (2 * (-1 + d))) ∧
      (∫⁻ j, ENNReal.ofReal ((2 * (h / r)) * E j i) ∂μ) ≤ ENNReal.ofReal ((A*C) * (h / r) * h * r ^ d) := by
  intro i
  obtain ⟨h₁,h₂,h₃⟩ := hrow i
  refine ⟨?_,?_,?_⟩
  · simp_rw [he,fun j => mul_pow C (F i j) 2]
    exact (mthree_drift_lintegral_scale (sq_nonneg C) h₁).trans_eq (by congr 1; ring)
  · simp_rw [he,mul_left_comm (2*(h/r)) C,fun j => mul_pow C (2*(h/r)*F i j) 2]
    exact (mthree_drift_lintegral_scale (sq_nonneg C) h₂).trans_eq (by congr 1; ring)
  · simp_rw [he,mul_left_comm (2*(h/r)) C]
    exact (mthree_drift_lintegral_scale hC h₃).trans_eq (by congr 1; ring)

end RieszChaos.ProofsB
