module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section
namespace ChaosF.S6
open Set MeasureTheory

/-- Uniform sliding-window variation bound, independent of the
maximum derivative of the profile. The profile may be extended
constantly to the negative half-axis before applying this lemma. -/
theorem restore_cutoff_sliding_mass (f : ℝ → ℝ) (hf : Continuous f)
    (h0 : ∀ u, 0 ≤ f u) (h1 : ∀ u, f u ≤ 1)
    (d R : ℝ) (hd : 0 ≤ d) :
    (∫ r in 0..R, (f (r-d)-f (r+d))) ≤ 2*d := by
  have hfi (a b : ℝ) : IntervalIntegrable f volume a b := hf.intervalIntegrable _ _
  have hleft : IntervalIntegrable (fun r => f (r-d)) volume 0 R :=
    (hf.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _
  have hright : IntervalIntegrable (fun r => f (r+d)) volume 0 R :=
    (hf.comp (continuous_id.add continuous_const)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hleft hright]
  simp_rw [sub_eq_add_neg]
  rw [intervalIntegral.integral_comp_add_right,intervalIntegral.integral_comp_add_right,
    zero_add,zero_add]
  have hl := intervalIntegral.integral_add_adjacent_intervals (hfi (-d) d) (hfi d (R + -d))
  have hr := intervalIntegral.integral_add_adjacent_intervals (hfi d (R + -d)) (hfi (R + -d) (R+d))
  rw [←hl,←hr]
  have hneg : -d ≤ d := by linarith
  have hend : R + -d ≤ R+d := by linarith
  have hA : (∫ r in -d..d, f r) ≤ ∫ _r in -d..d,(1:ℝ) :=
    intervalIntegral.integral_mono_on hneg (hfi _ _) intervalIntegrable_const (fun r _ => h1 r)
  have hB : 0 ≤ ∫ r in R + -d..R+d, f r :=
    intervalIntegral.integral_nonneg hend (fun r _ => h0 r)
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_one] at hA
  linarith

end ChaosF.S6
