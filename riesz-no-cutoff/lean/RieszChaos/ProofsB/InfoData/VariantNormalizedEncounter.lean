module
public import RieszChaos.ProofsB.InfoData.VariantExponentContinuity

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped RealInnerProductSpace Interval

/-- The integrable normalized encounter envelope, independently of the
two crossing endpoints. -/
theorem w1_variant_normal_tail (a b : ℝ) (ha : 0≤a) (hb : 0≤b) :
    ∫ u in (-a)..b,(1+|u|)^(-(3/2:ℝ))≤4 := by
  let g := fun u : ℝ=>(1+|u|)^(-(3/2:ℝ))
  have hg : Continuous g := (continuous_const.add continuous_abs).rpow_const
    (fun u=>Or.inl (by change 1+|u|≠0; linarith [abs_nonneg u]))
  have hpos (c : ℝ) (hc : 0≤c) : ∫ u in 0..c,g u≤2 := by
    have he : ∫ u in 0..c,g u=∫ u in 1..(1+c),u^(-(3/2:ℝ)) := by
      have H := intervalIntegral.integral_comp_add_left (fun u : ℝ=>u^(-(3/2:ℝ))) 1 (a:=0) (b:=c)
      simp only [add_zero] at H
      rw [←H]
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le hc] at hu
      unfold g
      rw [abs_of_nonneg hu.1]
    rw [he,integral_rpow (Or.inr ⟨by norm_num,by rw [uIcc_of_le (by linarith : (1:ℝ)≤1+c)]; norm_num⟩)]
    have H : 0≤(1+c)^(-(1/2:ℝ)) := Real.rpow_nonneg (by positivity) _
    norm_num
    linarith
  have hneg : ∫ u in (-a)..0,g u=∫ u in 0..a,g u := by
    have H := intervalIntegral.integral_comp_neg g (a:=0) (b:=a)
    have he : (fun u=>g (-u))=g := by funext u; unfold g; rw [abs_neg]
    rw [he,neg_zero] at H
    exact H.symm
  change ∫ u in (-a)..b,g u≤4
  rw [←intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable _ 0) (hg.intervalIntegrable 0 _),hneg]
  linarith [hpos a ha,hpos b hb]

/-- Uniform comparison of the normalized variant impulse and the
normalized Coulomb impulse. This is the quantitative dominated
convergence in the manuscript; no lower bound on the surviving scale
depends on how close alpha is to two. -/
theorem w1_variant_normal_impulse_compare {α a b : ℝ} (hα : 7/4≤α ∧ α≤2)
    (ha : 0≤a) (hb : 0≤b) (A Y : ℝ→Pos)
    (hA : ContinuousOn A (Icc (-a) b)) (hY : ContinuousOn Y (Icc (-a) b))
    (hAb : ∀ u∈Icc (-a) b,‖A u‖≤3)
    (hYb : ∀ u∈Icc (-a) b,(1+|u|)/4≤‖Y u‖) :
    |(∫ u in (-a)..b,(inner ℝ (A u) (rieszKernel α (Y u))))-
      (∫ u in (-a)..b,(inner ℝ (A u) (rieszKernel 2 (Y u))))|≤1536*(2-α) := by
  have hab : -a≤b := by linarith
  have hYp (u : ℝ) (hu : u∈Icc (-a) b) : 0<‖Y u‖ :=
    (by linarith [abs_nonneg u] : 0<(1+|u|)/4).trans_le (hYb u hu)
  have hk (β : ℝ) : ContinuousOn (fun u=>rieszKernel β (Y u)) (Icc (-a) b) := by
    intro u hu
    exact (hasFDerivAt_rieszKernel (norm_pos_iff.mp (hYp u hu))).continuousAt.comp_continuousWithinAt (hY u hu)
  have hi (β : ℝ) : IntervalIntegrable (fun u=>(inner ℝ (A u) (rieszKernel β (Y u)))) volume (-a) b :=
    (hA.inner (hk β)).intervalIntegrable_of_Icc hab
  let g := fun u : ℝ=>384*(2-α)*(1+|u|)^(-(3/2:ℝ))
  have hg : Continuous g := continuous_const.mul ((continuous_const.add continuous_abs).rpow_const
    (fun u=>Or.inl (by change 1+|u|≠0; linarith [abs_nonneg u])))
  have H (u : ℝ) (hu : u∈Icc (-a) b) :
      |(inner ℝ (A u) (rieszKernel α (Y u)))-(inner ℝ (A u) (rieszKernel 2 (Y u)))|≤g u := by
    rw [←inner_sub_right]
    have hnorm := w1_variant_normal_kernel_difference hα (Y u) (by linarith [hYb u hu,abs_nonneg u])
    have hpow : ‖Y u‖^(-(3/2:ℝ))≤8*(1+|u|)^(-(3/2:ℝ)) := by
      calc
        _≤((1+|u|)/4)^(-(3/2:ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (hYb u hu) (by norm_num)
        _=_ := by
          rw [Real.div_rpow (by positivity) (by norm_num : (0:ℝ)≤4),div_eq_mul_inv,mul_comm]
          have he : (4:ℝ)^(-(3/2:ℝ))=(8:ℝ)⁻¹ := by norm_num [Real.rpow_neg (by norm_num : (0:ℝ)≤4),Real.rpow_div_two_eq_sqrt]
          rw [he]; norm_num
    have hbound := hnorm.trans (mul_le_mul_of_nonneg_left hpow (by linarith [hα.2]))
    exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul (hAb u hu) hbound (norm_nonneg _) (by norm_num)).trans_eq (by unfold g; ring))
  rw [←intervalIntegral.integral_sub (hi α) (hi 2)]
  calc
    _≤∫ u in (-a)..b,|(inner ℝ (A u) (rieszKernel α (Y u)))-(inner ℝ (A u) (rieszKernel 2 (Y u)))| :=
      intervalIntegral.abs_integral_le_integral_abs hab
    _≤∫ u in (-a)..b,g u := intervalIntegral.integral_mono_on hab ((hi α).sub (hi 2)).abs
      (hg.intervalIntegrable _ _) H
    _=384*(2-α)*(∫ u in (-a)..b,(1+|u|)^(-(3/2:ℝ))) := intervalIntegral.integral_const_mul _ _
    _≤_ := (mul_le_mul_of_nonneg_left (w1_variant_normal_tail a b ha hb) (by linarith [hα.2])).trans_eq (by ring)

end RieszChaos.ProofsB
