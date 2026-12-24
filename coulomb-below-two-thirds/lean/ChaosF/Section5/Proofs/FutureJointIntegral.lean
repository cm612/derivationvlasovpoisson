module
public import ChaosF.Section5.Proofs.VisitGramScale
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set
open scoped Interval

/-- The first of the two elementary inverse-power integrations in the
joint past/future occupation bound. No logarithmic loss. -/
theorem future_inv_cube_integral (a b : ℝ) (ha : 0<a) (hb : 0≤b) :
    (∫ s in (0:ℝ)..b, ((a+s)^3)⁻¹) ≤ (2*a^2)⁻¹ := by
  have h0 : (0:ℝ)∉uIcc a (b+a) := by
    rw [uIcc_of_le (by linarith : a≤b+a)]
    exact fun h=>by linarith [h.1]
  have he := integral_zpow (a:=a) (b:=b+a) (n:=(-3:ℤ)) (Or.inr ⟨by norm_num,h0⟩)
  have hEq : (∫ s in (0:ℝ)..b,((a+s)^3)⁻¹) = ∫ s in a..b+a,s^(-3:ℤ) := by
    calc
      _ = ∫ s in (0:ℝ)..b,(a+s)^(-3:ℤ) := by norm_num
      _ = ∫ s in a+0..a+b,s^(-3:ℤ) := intervalIntegral.integral_comp_add_left (fun x : ℝ=>x^(-3:ℤ)) a
      _ = _ := by rw [add_zero,add_comm a b]
  rw [hEq,he]
  norm_num
  have hnon : 0≤((b+a)^2)⁻¹ := by positivity
  calc
    _ ≤ (a^2)⁻¹/2 := by linarith
    _ = _ := by ring

/-- The second elementary inverse-power integration. -/
theorem future_inv_square_integral (a b : ℝ) (ha : 0<a) (hb : 0≤b) :
    (∫ s in (0:ℝ)..b, ((a+s)^2)⁻¹) ≤ a⁻¹ := by
  have h0 : (0:ℝ)∉uIcc a (b+a) := by
    rw [uIcc_of_le (by linarith : a≤b+a)]
    exact fun h=>by linarith [h.1]
  have he := integral_zpow (a:=a) (b:=b+a) (n:=(-2:ℤ)) (Or.inr ⟨by norm_num,h0⟩)
  have hEq : (∫ s in (0:ℝ)..b,((a+s)^2)⁻¹) = ∫ s in a..b+a,s^(-2:ℤ) := by
    calc
      _ = ∫ s in (0:ℝ)..b,(a+s)^(-2:ℤ) := by norm_num
      _ = ∫ s in a+0..a+b,s^(-2:ℤ) := intervalIntegral.integral_comp_add_left (fun x : ℝ=>x^(-2:ℤ)) a
      _ = _ := by rw [add_zero,add_comm a b]
  rw [hEq,he]
  norm_num
  have hp : 0≤(b+a)⁻¹ := by positivity
  linarith

/-- Uniform smooth majorant of the two-time density envelope. The two
cases are separation below or above the ratio Y/u. -/
theorem future_joint_majorant (Y u d : ℝ) (hY : 0<Y) (hu : 0<u) (hd : 0≤d) :
    min (u^3) (Y^3/d^3)≤8*Y^3*((Y/u+d)^3)⁻¹ := by
  let a := Y/u
  have ha : 0<a := div_pos hY hu
  have he : a*u=Y := by unfold a; field_simp
  change min (u^3) (Y^3/d^3)≤8*Y^3*((a+d)^3)⁻¹
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity : 0<(a+d)^3)).mpr
  by_cases h : d≤a
  · calc
      _ ≤ u^3*(a+d)^3 := mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ ≤ u^3*(2*a)^3 := by gcongr; linarith
      _ = 8*Y^3 := by rw [← he]; ring
  · have hd' : 0<d := ha.trans (lt_of_not_ge h)
    calc
      _ ≤ (Y^3/d^3)*(a+d)^3 := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ ≤ (Y^3/d^3)*(2*d)^3 := by gcongr; linarith
      _ = 8*Y^3 := by field_simp; ring

/-- Double integration over opposite sides of the step endpoint of
the two-time density envelope, with arbitrary finite horizons. -/
theorem future_joint_integral (Y u H T : ℝ) (hY : 0<Y) (hu : 0<u) (hH : 0≤H) (hT : 0≤T) :
    (∫ t in (0:ℝ)..H, ∫ s in (0:ℝ)..T, min (u^3) (Y^3/(t+s)^3))≤4*Y^2*u := by
  let a := Y/u
  have ha : 0<a := div_pos hY hu
  have he : a*u=Y := by unfold a; field_simp
  have hinner (t : ℝ) (ht : 0≤t) :
      (∫ s in (0:ℝ)..T,min (u^3) (Y^3/(t+s)^3))≤4*Y^3*((a+t)^2)⁻¹ := by
    rw [intervalIntegral.integral_of_le hT]
    have hcont : ContinuousOn (fun s : ℝ=>8*Y^3*((a+t+s)^3)⁻¹) (Icc 0 T) := by
      apply continuousOn_const.mul
      apply ContinuousOn.inv₀ (by fun_prop)
      intro s hs
      exact ne_of_gt (by positivity [hs.1])
    have hint := (hcont.integrableOn_compact (μ:=volume) isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hle := integral_mono_of_nonneg (μ:=volume.restrict (Ioc 0 T))
      (f:=fun s=>min (u^3) (Y^3/(t+s)^3))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs=>le_min (by positivity) (by positivity [hs.1.le]))
      hint (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs=>by
        simpa only [a,add_assoc] using future_joint_majorant Y u (t+s) hY hu (by positivity [hs.1.le]))
    refine hle.trans ?_
    rw [← intervalIntegral.integral_of_le hT,intervalIntegral.integral_const_mul]
    have hh := mul_le_mul_of_nonneg_left (future_inv_cube_integral (a+t) T (by positivity) hT) (show 0≤8*Y^3 by positivity)
    exact hh.trans_eq (by rw [mul_inv]; ring)
  rw [intervalIntegral.integral_of_le hH]
  have hcont : ContinuousOn (fun t : ℝ=>4*Y^3*((a+t)^2)⁻¹) (Icc 0 H) := by
    apply continuousOn_const.mul
    apply ContinuousOn.inv₀ (by fun_prop)
    intro t ht
    exact ne_of_gt (by positivity [ht.1])
  have hint := (hcont.integrableOn_compact (μ:=volume) isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hle := integral_mono_of_nonneg (μ:=volume.restrict (Ioc 0 H))
    (f:=fun t=>∫ s in (0:ℝ)..T,min (u^3) (Y^3/(t+s)^3))
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht=>by
      change 0≤∫ s in (0:ℝ)..T,min (u^3) (Y^3/(t+s)^3)
      rw [intervalIntegral.integral_of_le hT]
      exact integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs=>le_min (by positivity) (by positivity [ht.1.le,hs.1.le])))
    hint (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht=>hinner t ht.1.le)
  refine hle.trans ?_
  rw [← intervalIntegral.integral_of_le hH,intervalIntegral.integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (future_inv_square_integral a H ha hH) (show 0≤4*Y^3 by positivity)).trans_eq (by unfold a; field_simp)
end ChaosF.Proofs
