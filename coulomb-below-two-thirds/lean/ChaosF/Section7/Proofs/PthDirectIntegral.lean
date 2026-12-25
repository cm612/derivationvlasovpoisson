module

public import ChaosF.Section6.Proofs.PairCapOccupation

@[expose] public section

namespace ChaosF.Proofs
open Set MeasureTheory
set_option backward.isDefEq.respectTransparency false

private theorem pth_direct_profile_bound {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    4 / (max r x)^2 ≤ (16 / r^2) * (1 + x/r) ^ (-(2 : ℝ)) := by
  have hmax : 0 < max r x := hr.trans_le (le_max_left _ _)
  have hsum : 0 < r + x := add_pos_of_pos_of_nonneg hr hx
  have hbase : 0 < 1 + x/r := by positivity
  have hsq : (r+x)^2 ≤ (2 * max r x)^2 := pow_le_pow_left₀ hsum.le
    (by linarith [le_max_left r x, le_max_right r x]) 2
  calc
    _ ≤ 16 / (r+x)^2 := (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith only [hsq])
    _ = _ := by
      rw [Real.rpow_neg hbase.le, Real.rpow_two]
      have he : 1 + x/r = (r+x)/r := by field_simp [hr.ne']
      rw [he]
      field_simp [hr.ne', hsum.ne']

private theorem pth_direct_weighted_upper {a b t T : ℝ} (hab : a ≤ b) (hbt : b ≤ t)
    (ht : t-a ≤ T) {f F : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (hF : ContinuousOn F (Icc a b)) (h₀ : ∀ u ∈ Icc a b, 0 ≤ F u)
    (hle : ∀ u ∈ Icc a b, f u ≤ F u) :
    (∫ u in a..b, (t-u)*f u) ≤ T * ∫ u in a..b, F u := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hab
  · have htime : ContinuousOn (fun u : ℝ => t-u) (Icc a b) := continuousOn_const.sub continuousOn_id
    exact (htime.mul hf).intervalIntegrable_of_Icc hab
  · exact ((show ContinuousOn (fun _ : ℝ => T) (Icc a b) from continuousOn_const).mul hF).intervalIntegrable_of_Icc hab
  · intro u hu
    have htu : 0 ≤ t-u := sub_nonneg.mpr (hu.2.trans hbt)
    exact (mul_le_mul_of_nonneg_left (hle u hu) htu).trans
      (mul_le_mul_of_nonneg_right (by linarith [hu.1]) (h₀ u hu))

/-- The direct kernel integral is bounded by the smaller of the step length and the
projected crossing duration, times the time weight. -/
theorem pth_direct_integral {a b t w r T : ℝ} (hab : a ≤ b) (hbt : b ≤ t) (ht : t - a ≤ T)
    (hr : 0 < r) (hw : 0 < w) (g g' f : ℝ → ℝ)
    (hd : ∀ u ∈ Icc a b, HasDerivAt g (g' u) u) (hc : ContinuousOn g' (Icc a b))
    (hm : ∀ u ∈ Icc a b, w/2 ≤ g' u) (hf : ContinuousOn f (Icc a b))
    (hb : ∀ u ∈ Icc a b, f u ≤ 4 / (max r |g u|)^2) :
    (∫ u in a..b, (t-u)*f u) ≤ 64 / r^2 * min (b-a) (r/w) * T := by
  have hT : 0 ≤ T := by linarith
  have hr₂ : 0 < r ^ 2 := by positivity
  have hc₁ : (∫ u in a..b, (t-u)*f u) ≤ 64/r^2*(b-a)*T := by
    have hh := pth_direct_weighted_upper hab hbt ht hf
      (F := fun _ => 4/r^2) continuousOn_const (fun _ _ => by positivity)
      (fun u hu => (hb u hu).trans (div_le_div_of_nonneg_left (by norm_num) hr₂
        (pow_le_pow_left₀ hr.le (le_max_left _ _) 2)))
    rw [intervalIntegral.integral_const, smul_eq_mul] at hh
    refine hh.trans ?_
    calc
      _ = (4/r^2)*(b-a)*T := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by norm_num) hr₂.le) (sub_nonneg.mpr hab)) hT
  let ϕ := fun u => (1 + |g u| / r) ^ (-(2 : ℝ))
  have hbase : ContinuousOn (fun u => 1 + |g u| / r) (Icc a b) :=
    continuousOn_const.add ((HasDerivAt.continuousOn hd).abs.div_const r)
  have hϕ : ContinuousOn ϕ (Icc a b) := hbase.rpow_const (fun u _ => Or.inl (by positivity))
  have hϕ₀ (u : ℝ) : 0 ≤ ϕ u := by unfold ϕ; positivity
  have hocc := pi_projection_occupation r (w/2) a b hr (by positivity) hab g g' hd hc hm
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab] at hocc
  change (∫ u in a..b, ϕ u) ≤ 2 * r / (w / 2) at hocc
  have hc₂ : (∫ u in a..b, (t-u)*f u) ≤ 64/r^2*(r/w)*T := by
    have hh := pth_direct_weighted_upper hab hbt ht hf
      (F := fun u => (16/r^2)*ϕ u)
      ((show ContinuousOn (fun _ : ℝ => 16/r^2) (Icc a b) from continuousOn_const).mul hϕ)
      (fun u _ => mul_nonneg (by positivity) (hϕ₀ u))
      (fun u hu => (hb u hu).trans (pth_direct_profile_bound hr (abs_nonneg _)))
    rw [intervalIntegral.integral_const_mul] at hh
    refine hh.trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hocc (by positivity)) hT).trans_eq ?_)
    field_simp [hr.ne', hw.ne']
    ring
  by_cases h : b-a ≤ r/w
  · simpa only [min_eq_left h] using hc₁
  · simpa only [min_eq_right (le_of_not_ge h)] using hc₂

end ChaosF.Proofs
