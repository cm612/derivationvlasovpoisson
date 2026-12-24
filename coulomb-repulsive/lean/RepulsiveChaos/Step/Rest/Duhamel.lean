module
public import RepulsiveChaos.Setting.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

/-- Duhamel for relative positions, with either endpoint as launch.
The oriented integral identity retains the sign of the backwards launch. -/
theorem duhamel_relative (a t : ℝ) (Z W A : ℝ → Pos)
    (hZ : ∀ v ∈ uIcc a t, HasDerivAt Z (W v) v)
    (hW : ∀ v ∈ uIcc a t, HasDerivAt W (A v) v)
    (hA : IntervalIntegrable A volume a t)
    (hZ0 : Z a=0) (hW0 : W a=0) :
    Z t = ∫ v in a..t,(t-v) • A v := by
  have hcw : ContinuousOn W (uIcc a t) := HasDerivAt.continuousOn hW
  have hWi : IntervalIntegrable W volume a t := hcw.intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hZ hWi
  rw [hZ0,sub_zero] at hFTC
  have hd (v : ℝ) : HasDerivAt (fun v : ℝ => t-v) (-1) v := by
    simpa using (hasDerivAt_id v).const_sub t
  have h := intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivWithinAt
    (fun v _ => (hd v).hasDerivWithinAt) (fun v hv => (hW v hv).hasDerivWithinAt)
    (continuous_const.intervalIntegrable a t) hA
  change (∫ v in a..t,(t-v) • A v) = (t-t) • W t-(t-a) • W a-∫ v in a..t,(-1:ℝ) • W v at h
  rw [hW0,sub_self,zero_smul,smul_zero,sub_zero] at h
  simp only [neg_smul,one_smul,intervalIntegral.integral_neg,zero_sub,neg_neg] at h
  exact hFTC.symm.trans h.symm

/-- Norm form on the unordered interval between launch and target. -/
theorem duhamel_relative_norm (a t : ℝ) (Z W A : ℝ → Pos)
    (hZ : ∀ v ∈ uIcc a t, HasDerivAt Z (W v) v)
    (hW : ∀ v ∈ uIcc a t, HasDerivAt W (A v) v)
    (hA : ContinuousOn A (uIcc a t))
    (hZ0 : Z a=0) (hW0 : W a=0) :
    ‖Z t‖ ≤ ∫ v in uIcc a t, |t-v| * ‖A v‖ := by
  rw [duhamel_relative a t Z W A hZ hW hA.intervalIntegrable hZ0 hW0]
  refine (intervalIntegral.norm_integral_le_integral_norm_uIoc).trans_eq ?_
  simp_rw [norm_smul,Real.norm_eq_abs]
  unfold Set.uIoc Set.uIcc
  exact integral_Icc_eq_integral_Ioc.symm

end RepulsiveChaos.StepRest
