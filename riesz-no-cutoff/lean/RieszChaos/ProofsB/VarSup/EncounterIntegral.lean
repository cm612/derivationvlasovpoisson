module

public import RieszChaos.ProofsB.RadialMoment

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set

private theorem continuous_rpow_radius {r : ℝ} (hr : 0 < r) (p : ℝ) :
    Continuous (fun s : ℝ => (r + |s|) ^ p) :=
  continuous_iff_continuousAt.mpr fun s =>
    (continuous_const.add continuous_abs).continuousAt.rpow_const
      (Or.inl (add_pos_of_pos_of_nonneg hr (abs_nonneg s)).ne')

private theorem encounter_half_integral {r α c : ℝ} (hr : 0 < r) (hα : 2 < α)
    (hc : 0 ≤ c) :
    (∫ s in 0..c, (r + |s|) ^ (-α)) ≤ r ^ (1 - α) := by
  have hshift : (∫ s in 0..c, (r + |s|) ^ (-α)) =
      ∫ s in r..r+c, s ^ (-α) := by
    calc
      (∫ s in 0..c, (r + |s|) ^ (-α)) = ∫ s in 0..c, (r + s) ^ (-α) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hc]
        intro s hs
        simp only [abs_of_nonneg hs.1]
      _ = _ := by
        simpa only [add_zero] using
          (intervalIntegral.integral_comp_add_left (f := fun s : ℝ => s ^ (-α))
            (a := 0) (b := c) r)
  have hzero : (0 : ℝ) ∉ uIcc r (r+c) := by
    rw [uIcc_of_le (le_add_of_nonneg_right hc)]
    exact fun h => hr.not_ge h.1
  rw [hshift, integral_rpow (Or.inr ⟨by linarith, hzero⟩)]
  have hexp : -α + 1 = 1 - α := by ring
  rw [hexp, div_le_iff_of_neg (by linarith : 1 - α < 0)]
  have hpow := Real.rpow_nonneg (show 0 ≤ r+c by linarith) (1-α)
  have hscale := Real.rpow_nonneg hr.le (1-α)
  nlinarith

set_option maxHeartbeats 300000 in
/-- Integrating the encounter profile gives a positive bound at scale
`r^(1-α)` when the error coefficient is sufficiently small. -/
theorem varSup_encounter_integral {α r a b θ : ℝ} (hα : 2 < α ∧ α < 3) (hr : 0 < r)
    (ha : r ≤ a) (hb : r ≤ b) (hθ : 0 ≤ θ) (ht : θ ≤ 1/100000000)
    (F : ℝ → ℝ) (hf : ContinuousOn F (Icc (-a) b))
    (hl : ∀ s ∈ Icc (-a) b,
      r * (r + |s|) ^ (-(1+α)) / 256 - 2048 * θ * (r + |s|) ^ (-α) ≤ F s) :
    r ^ (1-α) / 4096 ≤ ∫ s in (-a)..b, F s := by
  let P (s : ℝ) := r * (r + |s|) ^ (-(1+α)) / 256
  let W (s : ℝ) := (r + |s|) ^ (-α)
  have hP : Continuous P :=
    (continuous_const.mul (continuous_rpow_radius hr _)).div_const _
  have hW : Continuous W := continuous_rpow_radius hr _
  have hE : Continuous (fun s => 2048 * θ * W s) := continuous_const.mul hW
  have hab : -a ≤ b := by linarith
  have hrr : -r ≤ r := by linarith
  have hPcore : r ^ (1-α) / 2048 ≤ ∫ s in (-r)..r, P s := by
    have hpow : ∀ s ∈ Icc (-r) r, r ^ (-α) / 4096 ≤ P s := by
      intro s hs
      have hs' : |s| ≤ r := abs_le.mpr hs
      have hbase : 0 < r + |s| := add_pos_of_pos_of_nonneg hr (abs_nonneg s)
      have hscale : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        norm_num
      have hcomm : r * r ^ (-(1+α)) = r ^ (-α) := by
        have he : 1 + -(1+α) = -α := by ring
        rw [← he, Real.rpow_add hr, Real.rpow_one]
      calc
        r ^ (-α) / 4096 = r * ((2 : ℝ) ^ (-(4 : ℝ)) * r ^ (-(1+α))) / 256 := by
          rw [hscale, ← hcomm]
          ring
        _ ≤ P s := by
          have h₂ := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
            (show -(4 : ℝ) ≤ -(1+α) by linarith [hα.2])
          have hrad := Real.rpow_le_rpow_of_nonpos hbase
            (show r + |s| ≤ 2*r by linarith) (show -(1+α) ≤ 0 by linarith [hα.1])
          rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le] at hrad
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              ((mul_le_mul_of_nonneg_right h₂ (Real.rpow_nonneg hr.le _)).trans hrad)
              hr.le) (by norm_num)
    have hmul : r ^ (1-α) = r * r ^ (-α) := by
      rw [sub_eq_add_neg, Real.rpow_add hr, Real.rpow_one]
    calc
      r ^ (1-α) / 2048 = ∫ _ : ℝ in (-r)..r, r ^ (-α) / 4096 := by
        rw [intervalIntegral.integral_const, smul_eq_mul, hmul]
        ring
      _ ≤ _ := intervalIntegral.integral_mono_on hrr
        (continuous_const.intervalIntegrable _ _) (hP.intervalIntegrable _ _) hpow
  have hPfull : (∫ s in (-r)..r, P s) ≤ ∫ s in (-a)..b, P s := by
    apply intervalIntegral.integral_mono_interval (neg_le_neg ha) hrr hb _
      (hP.intervalIntegrable _ _)
    exact Filter.Eventually.of_forall fun s =>
      div_nonneg (mul_nonneg hr.le (Real.rpow_nonneg (by positivity) _)) (by norm_num)
  have hreflect : (∫ s in (-a)..0, W s) = ∫ s in 0..a, W s := by
    simpa only [W, abs_neg, neg_zero, neg_neg] using
      (intervalIntegral.integral_comp_neg (f := W) (a := -a) (b := 0))
  have hWfull : (∫ s in (-a)..b, W s) ≤ 2 * r ^ (1-α) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hW.intervalIntegrable (-a) 0)
      (hW.intervalIntegrable 0 b), hreflect]
    linarith [encounter_half_integral hr hα.1 (hr.le.trans ha),
      encounter_half_integral hr hα.1 (hr.le.trans hb)]
  have hF : (∫ s in (-a)..b, P s - 2048 * θ * W s) ≤ ∫ s in (-a)..b, F s :=
    intervalIntegral.integral_mono_on hab ((hP.sub hE).intervalIntegrable _ _)
      (hf.intervalIntegrable_of_Icc hab) hl
  rw [intervalIntegral.integral_sub (hP.intervalIntegrable _ _) (hE.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at hF
  have herror := mul_le_mul_of_nonneg_left hWfull (show 0 ≤ 2048 * θ by positivity)
  have hcoeff := mul_le_mul_of_nonneg_right ht (Real.rpow_nonneg hr.le (1-α))
  linarith [Real.rpow_nonneg hr.le (1-α)]
