module

public import RieszChaos.ProofsB.Dense.TimeOrderedSquare
public import RieszChaos.ProofsB.Dense.DiagonalKernelEnvelope

/-! # The squared actual time integral is controlled by the radial convolution -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped ENNReal

/-- A bounded centring/far contribution has a bounded square. The singular
part of the square is the product of two radial profiles at ordered times. -/
theorem dense_diagonal_time_integral {b q : ℝ→ℝ} {t C D ξ : ℝ}
    (ht : 0≤t) (hC : 0≤C) (hD : 0≤D) (hξ : 0≤ξ)
    (hQ : Measurable q) (hq0 : ∀ s, 0≤q s)
    (hqi : IntegrableOn q (Ioc (0:ℝ) t)) (hbi : IntegrableOn b (Ioc (0:ℝ) t))
    (hbd : ∀ s∈Ioc (0:ℝ) t, |b s| ≤ 4*D*ξ*q s+C) :
    ENNReal.ofReal ((∫ s in (0:ℝ)..t, b s)^2) ≤
      ENNReal.ofReal (64*D^2*ξ^2) *
        (∫⁻ s in Ioc (0:ℝ) t, ∫⁻ h in Ioc (0:ℝ) t, ENNReal.ofReal (q s*q (s+h))) +
      ENNReal.ofReal (2*C^2*t^2) := by
  let μ : Measure ℝ := volume.restrict (Ioc (0:ℝ) t)
  let Q := ∫ s, q s ∂μ
  have hQ0 : 0≤Q := integral_nonneg hq0
  have hc : Integrable (fun _ : ℝ=>C) μ := integrable_const _
  have h1 : |∫ s in (0:ℝ)..t, b s| ≤ 4*D*ξ*Q+C*t := by
    rw [intervalIntegral.integral_of_le ht]
    change |∫ s, b s ∂μ| ≤ _
    calc
      _ ≤ ∫ s, |b s| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ s, (4*D*ξ*q s+C) ∂μ := by
        apply integral_mono_ae hbi.abs ((hqi.const_mul _).add hc)
        exact (ae_restrict_mem measurableSet_Ioc).mono hbd
      _ = _ := by
        rw [integral_add (hqi.const_mul _) hc,integral_const_mul,integral_const]
        simp [Q,μ,Measure.real,Measure.restrict_apply,measurableSet_Ioc,Real.volume_Ioc,
          ENNReal.toReal_ofReal ht,mul_comm C]
  have hR : (4*D*ξ*Q+C*t)^2 ≤ 32*D^2*ξ^2*Q^2+2*C^2*t^2 := by
    nlinarith only [sq_nonneg (4*D*ξ*Q-C*t)]
  have hs : (ENNReal.ofReal Q)^2 ≤ 2 *
      ∫⁻ s in Ioc (0:ℝ) t, ∫⁻ h in Ioc (0:ℝ) t, ENNReal.ofReal (q s*q (s+h)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hqi (Filter.Eventually.of_forall hq0)]
    simp_rw [ENNReal.ofReal_mul (hq0 _)]
    exact
      (dense_time_ordered_square (hq:=ENNReal.measurable_ofReal.comp hQ) ht)
  calc
    _ ≤ ENNReal.ofReal (32*D^2*ξ^2*Q^2+2*C^2*t^2) := by
      apply ENNReal.ofReal_le_ofReal
      have h := (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans hR
      simpa only [sq_abs] using h
    _ = ENNReal.ofReal (32*D^2*ξ^2)*(ENNReal.ofReal Q)^2 + ENNReal.ofReal (2*C^2*t^2) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by positivity : 0≤32*D^2*ξ^2), ENNReal.ofReal_pow hQ0]
    _ ≤ _ := by
      refine add_le_add_left ((mul_le_mul' le_rfl hs).trans_eq ?_) _
      rw [← mul_assoc]
      congr 2
      rw [show (2:ℝ≥0∞)=ENNReal.ofReal 2 by norm_num,← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

end RieszChaos.ProofsB
