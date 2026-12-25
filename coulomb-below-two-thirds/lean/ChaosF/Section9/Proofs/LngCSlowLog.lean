module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # A regularized logarithm for the slow velocity estimates -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set

noncomputable def lngC_slow_log (ε x : ℝ) := ∫ y in (0 : ℝ)..x, 1 / (ε + |y|)

private lemma lngC_slow_log_cont {ε : ℝ} (hε : 0 < ε) :
    Continuous (fun y : ℝ => 1 / (ε + |y|)) :=
  continuous_const.div (continuous_const.add continuous_abs)
    (fun y => (hε.trans_le (le_add_of_nonneg_right (abs_nonneg y))).ne')

lemma lngC_slow_log_deriv {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (lngC_slow_log ε) (1 / (ε + |x|)) x := by
  have hc := lngC_slow_log_cont hε
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

private lemma lngC_slow_log_nonneg_arg {ε x : ℝ} (hε : 0 < ε) (hx : 0 ≤ x) :
    lngC_slow_log ε x = Real.log (1 + x / ε) := by
  have hcont : ContinuousOn (fun y : ℝ => 1 / (ε + y)) (Icc 0 x) :=
    continuousOn_const.div (continuousOn_const.add continuousOn_id)
      (fun _ hy => (hε.trans_le (le_add_of_nonneg_right hy.1)).ne')
  have hd : ∀ y ∈ Icc 0 x, HasDerivAt (fun u : ℝ => Real.log (ε + u)) (1 / (ε + y)) y := by
    intro y hy
    exact ((hasDerivAt_id y).const_add ε).log (hε.trans_le (le_add_of_nonneg_right hy.1)).ne'
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y hy => hd y (by simpa only [uIcc_of_le hx] using hy))
    (hcont.intervalIntegrable_of_Icc hx)
  calc
    _ = ∫ y in (0 : ℝ)..x, 1 / (ε + y) := by
      unfold lngC_slow_log
      apply intervalIntegral.integral_congr
      intro y hy
      rw [uIcc_of_le hx] at hy
      simp only [abs_of_nonneg hy.1]
    _ = Real.log (ε + x) - Real.log ε := by simpa only [add_zero] using hi
    _ = _ := by
      rw [← Real.log_div (hε.trans_le (le_add_of_nonneg_right hx)).ne' hε.ne']
      congr 1
      rw [add_div, div_self hε.ne']

private lemma lngC_slow_log_neg (ε x : ℝ) : lngC_slow_log ε (-x) = -lngC_slow_log ε x := by
  unfold lngC_slow_log
  rw [intervalIntegral.integral_symm (-x) 0]
  congr 1
  have h := intervalIntegral.integral_comp_neg (f := fun y : ℝ => 1 / (ε + |y|))
    (a := 0) (b := x)
  simpa only [abs_neg, neg_zero] using h.symm

lemma lngC_slow_log_bound {ε R x : ℝ} (hε : 0 < ε) (hx : |x| ≤ R) :
    |lngC_slow_log ε x| ≤ Real.log (1 + R / ε) := by
  have he : |lngC_slow_log ε x| = |lngC_slow_log ε (|x|)| := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, lngC_slow_log_neg, abs_neg]
  rw [he, lngC_slow_log_nonneg_arg hε (abs_nonneg x)]
  have hr : 1 ≤ 1 + |x| / ε := le_add_of_nonneg_right (div_nonneg (abs_nonneg x) hε.le)
  rw [abs_of_nonneg (Real.log_nonneg hr)]
  exact Real.log_le_log (zero_lt_one.trans_le hr)
    (add_le_add_right (div_le_div_of_nonneg_right hx hε.le) 1)

lemma lngC_slow_log_diff {ε L x y : ℝ} (hε : 0 < ε) (hl : 1 ≤ L)
    (hx : |lngC_slow_log ε x| ≤ L) (hy : |lngC_slow_log ε y| ≤ L) :
    |lngC_slow_log ε x - lngC_slow_log ε y| ≤ 4 * L * |x-y| / (ε+|x|) := by
  have hp : 0 < ε + |x| := hε.trans_le (le_add_of_nonneg_right (abs_nonneg x))
  have hL : 0 ≤ L := zero_le_one.trans hl
  by_cases hfar : (ε + |x|) / 2 ≤ |x-y|
  · have hsum := (abs_sub _ _).trans (add_le_add hx hy)
    refine hsum.trans ?_
    apply (le_div_iff₀ hp).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hfar hL]
  · have hd : ∀ t ∈ Icc (min x y) (max x y), ‖1 / (ε + |t|)‖ ≤ 2 / (ε + |x|) := by
      intro t ht
      have htx : |t-x| ≤ |x-y| := by
        rcases le_total x y with h | h
        · rw [min_eq_left h, max_eq_right h] at ht
          rw [abs_of_nonneg (sub_nonneg.mpr ht.1), abs_of_nonpos (sub_nonpos.mpr h)]
          linarith [ht.2]
        · rw [min_eq_right h, max_eq_left h] at ht
          rw [abs_of_nonpos (sub_nonpos.mpr ht.2), abs_of_nonneg (sub_nonneg.mpr h)]
          linarith [ht.1]
      have hxt := abs_sub_abs_le_abs_sub x t
      rw [abs_sub_comm x t] at hxt
      have hpt : 0 < ε + |t| := hε.trans_le (le_add_of_nonneg_right (abs_nonneg t))
      rw [Real.norm_of_nonneg (div_nonneg one_pos.le hpt.le)]
      apply (div_le_div_iff₀ hpt hp).mpr
      linarith [le_abs_self (|x| - |t|), lt_of_not_ge hfar]
    have hmv := (convex_Icc (min x y) (max x y)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (lngC_slow_log_deriv hε t).hasDerivWithinAt) hd
      (show y ∈ Icc (min x y) (max x y) from ⟨min_le_right _ _, le_max_right _ _⟩)
      (show x ∈ Icc (min x y) (max x y) from ⟨min_le_left _ _, le_max_left _ _⟩)
    simp only [Real.norm_eq_abs] at hmv
    refine hmv.trans ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)) hp.le

end ChaosF.Proofs
