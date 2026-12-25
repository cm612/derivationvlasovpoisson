module

public import RieszChaos.ProofsB.Mid.MidWeightedVisitTime

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set
open scoped Interval
set_option backward.isDefEq.respectTransparency false

/-- The differentiated spatial kernel has the extra factor u.
At α=2 the time integral is logarithmic; the arbitrary ε loss in
this bound handles it uniformly without changing any fixed power. -/
theorem mid_weighted_derivative_time {α a L ε : ℝ} (hα : 1<α) (hα2 : α≤2)
    (ha : 0<a) (ha1 : a≤1) (hL : 0≤L) (hL1 : L≤1)
    (hε : 0<ε) (hε1 : ε<1) :
    ∫ u in (0:ℝ)..L,u*(max a u)^(-α) ≤ a^(-ε)/ε := by
  have hc : Continuous (fun u : ℝ=>u*(max a u)^(-α)) :=
    continuous_id.mul ((continuous_const.max continuous_id).rpow_const
      (fun u=>Or.inl (ne_of_gt (ha.trans_le (le_max_left _ _)))))
  have hp : IntervalIntegrable (fun u : ℝ=>u^(-1+ε)) volume 0 L :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  rw [intervalIntegral.integral_of_le hL]
  have hpi : IntegrableOn (fun u : ℝ=>u^(-1+ε)) (Ioc 0 L) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hL).mp hp
  have hci : IntegrableOn (fun u : ℝ=>u*(max a u)^(-α)) (Ioc 0 L) :=
    hc.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have H := setIntegral_mono_on hci (hpi.const_mul (a^(-ε))) measurableSet_Ioc (fun u hu=>by
    let v := max a u
    have hv : 0<v := ha.trans_le (le_max_left _ _)
    have hv1 : v≤1 := max_le ha1 (hu.2.trans hL1)
    have h0 : 0<u := hu.1
    have huV : u≤v := le_max_right _ _
    calc u*v^(-α) ≤ v*v^(-α) := mul_le_mul_of_nonneg_right huV (Real.rpow_nonneg hv.le _)
      _ = v^(1-α) := by
        calc v*v^(-α) = v^(1:ℝ)*v^(-α) := by rw [Real.rpow_one]
          _ = v^(1-α) := by rw [←Real.rpow_add hv]; congr 1
      _ ≤ v^(-1:ℝ) := Real.rpow_le_rpow_of_exponent_ge hv hv1 (by linarith)
      _ = v^(-ε)*v^(-1+ε) := by rw [←Real.rpow_add hv]; congr 1; ring
      _ ≤ a^(-ε)*u^(-1+ε) := mul_le_mul
          (Real.rpow_le_rpow_of_nonpos ha (le_max_left _ _) (by linarith))
          (Real.rpow_le_rpow_of_nonpos h0 huV (by linarith))
          (Real.rpow_nonneg hv.le _) (Real.rpow_nonneg ha.le _))
  rw [integral_const_mul] at H
  have heq : (∫ u in Ioc (0:ℝ) L,u^(-1+ε))=(∫ u in (0:ℝ)..L,u^(-1+ε)) := (intervalIntegral.integral_of_le hL).symm
  rw [heq,integral_rpow (by left; linarith)] at H
  have he : -1+ε+1=ε := by ring
  rw [he,Real.zero_rpow (ne_of_gt hε),sub_zero] at H
  refine H.trans ?_
  have hpow : L^ε≤1 := Real.rpow_le_one hL hL1 hε.le
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hpow (inv_nonneg.mpr hε.le)).trans_eq (one_mul _)) (Real.rpow_nonneg ha.le _)

end RieszChaos.ProofsB
