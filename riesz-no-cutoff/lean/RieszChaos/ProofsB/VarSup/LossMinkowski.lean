module

public import RieszChaos.Setting.ProfileDefs
public import Mathlib.MeasureTheory.Integral.MeanInequalities

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory
open scoped ENNReal

/-- Countable Minkowski inequality for squared (L^2) bounds on nonnegative functions. -/
theorem varSup_loss_minkowski {μ : Measure Phase} [IsProbabilityMeasure μ]
    (F : ℕ → Phase → ℝ≥0∞) (hm : ∀ n, Measurable (F n)) (b : ℕ → ℝ≥0∞)
    (hb : ∀ n, (∫⁻ y, F n y ^ 2 ∂μ) ≤ b n ^ 2) :
    (∫⁻ y, (∑' n, F n y) ^ 2 ∂μ) ≤ (∑' n, b n) ^ 2 := by
  have hroot (n : ℕ) : (∫⁻ y, F n y ^ 2 ∂μ) ^ (1 / 2 : ℝ) ≤ b n := by
    refine (ENNReal.rpow_le_rpow (hb n) (by norm_num)).trans_eq ?_
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  have hpair (n m : ℕ) : (∫⁻ y, F n y * F m y ∂μ) ≤ b n * b m := by
    have hconj : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr (by norm_num)
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj
      (hm n).aemeasurable (hm m).aemeasurable
    simp only [Pi.mul_apply, ENNReal.rpow_two] at h
    exact h.trans (mul_le_mul' (hroot n) (hroot m))
  have hsplit (g : ℕ → ℝ≥0∞) : (∑' n, g n) ^ 2 = ∑' n, ∑' m, g n * g m := by
    simp only [pow_two, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  have hmeas (n m : ℕ) : Measurable (fun y => F n y * F m y) := (hm n).mul (hm m)
  calc
    (∫⁻ y, (∑' n, F n y) ^ 2 ∂μ) = ∫⁻ y, ∑' n, ∑' m, F n y * F m y ∂μ := by
      exact lintegral_congr fun y => hsplit (fun n => F n y)
    _ = ∑' n, ∑' m, ∫⁻ y, F n y * F m y ∂μ := by
      rw [lintegral_tsum (fun n => (Measurable.tsum (hmeas n)).aemeasurable)]
      congr with n
      exact lintegral_tsum (fun m => (hmeas n m).aemeasurable)
    _ ≤ ∑' n, ∑' m, b n * b m :=
      tsum_le_tsum fun n => tsum_le_tsum (hpair n)
    _ = (∑' n, b n) ^ 2 := (hsplit b).symm

end RieszChaos.ProofsB
