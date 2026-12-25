module
public import ChaosF.Section5.Proofs.CentralEdgeScales
public import ChaosF.Section5.Proofs.FutureJointIntegral

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical ChaosF.S5
open scoped Interval

/-- The two-time mass envelope loses only r³/(r+d)² when weighted by
the inverse square at the first time, for *every* first-ball radius. -/
theorem central_diag_dyadic_bound (y r d : ℝ) (hy : 0<y) (hr : 0<r) (hd : 0<d) :
    min (min (y^3) (r^3)) (y^3*r^3/d^3)/y^2≤4*r^3/(r+d)^2 := by
  have hmin : 0≤min (min (y^3) (r^3)) (y^3*r^3/d^3) := by positivity
  by_cases hdr : d≤r
  · have h₁ : min (min (y^3) (r^3)) (y^3*r^3/d^3)/y^2≤r := by
      apply (div_le_iff₀ (by positivity)).mpr
      by_cases hyr : y≤r
      · exact ((min_le_left _ _).trans (min_le_left _ _)).trans (by nlinarith only [mul_le_mul_of_nonneg_left hyr (sq_nonneg y)])
      · exact ((min_le_left _ _).trans (min_le_right _ _)).trans (by
          nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le (le_of_not_ge hyr) 2) hr.le])
    apply h₁.trans
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0≤r+d) (show r+d≤2*r by linarith) 2) hr.le]
  · have h₁ : min (min (y^3) (r^3)) (y^3*r^3/d^3)/y^2≤r^3/d^2 := by
      apply (div_le_iff₀ (by positivity)).mpr
      by_cases hyd : y≤d
      · apply (min_le_right _ _).trans
        apply (div_le_iff₀ (by positivity : 0<d^3)).mpr
        have he : (r^3/d^2*y^2)*d^3=r^3*y^2*d := by field_simp
        rw [he]
        nlinarith only [mul_le_mul_of_nonneg_left hyd (show 0≤r^3*y^2 by positivity)]
      · apply ((min_le_left _ _).trans (min_le_right _ _)).trans
        have he : r^3/d^2*y^2=r^3*y^2/d^2 := by ring
        rw [he]
        exact (le_div_iff₀ (by positivity)).mpr (by
          nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le (le_of_not_ge hyd) 2) (show 0≤r^3 by positivity)])
    apply h₁.trans
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0≤r+d) (show r+d≤2*d by linarith) 2) (show 0≤r^3 by positivity)]

/-- Opposite-time inverse-square integral for the initial lag.
The logarithmic divergence as r decreases is retained explicitly. -/
theorem central_diag_initial_integral (r h : ℝ) (hr : 0<r) (hh : 0≤h) :
    (∫ s in (0:ℝ)..h,∫ u in (0:ℝ)..h,((r+s+u)^2)⁻¹)≤Real.log ((r+h)/r) := by
  have hcont : ContinuousOn (fun s : ℝ=>(r+s)⁻¹) (Icc 0 h) := by
    apply ContinuousOn.inv₀ (by fun_prop)
    exact fun s hs=>ne_of_gt (by linarith [hs.1])
  have hi := (hcont.integrableOn_compact (μ:=volume) isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hle : (∫ s in (0:ℝ)..h,∫ u in (0:ℝ)..h,((r+s+u)^2)⁻¹)≤∫ s in (0:ℝ)..h,(r+s)⁻¹ := by
    rw [intervalIntegral.integral_of_le hh,intervalIntegral.integral_of_le hh]
    exact integral_mono_of_nonneg (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs=>intervalIntegral.integral_nonneg hh (fun u _=>by positivity))
      hi (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs=>future_inv_square_integral (r+s) h (by linarith [hs.1]) hh)
  have he : (∫ s in (0:ℝ)..h,(r+s)⁻¹)=Real.log ((r+h)/r) := by
    calc
      _ = ∫ s in r+0..r+h,s⁻¹ := intervalIntegral.integral_comp_add_left (fun x : ℝ=>x⁻¹) r
      _ = _ := by
        rw [add_zero,integral_inv]
        rw [uIcc_of_le (by linarith : r≤r+h)]
        exact fun h=>by linarith [h.1]
  exact hle.trans_eq he

/-- On a dyadic lag strictly away from zero the inverse-square integral
costs h/v, not a loss of a power of the smallest radius. -/
theorem central_diag_dyadic_integral (r h u v : ℝ) (hr : 0<r) (hh : 0≤h)
    (hv : 0<v) (huv : u≤v) (hvu : v≤2*u) :
    (∫ s in (0:ℝ)..h,∫ t in u..v,((r+s+t)^2)⁻¹)≤4*h/v := by
  have hinner (s : ℝ) (hs : 0≤s) : (∫ t in u..v,((r+s+t)^2)⁻¹)≤4/v := by
    have hle : (∫ t in u..v,((r+s+t)^2)⁻¹)≤∫ _t in u..v,4/v^2 := by
      rw [intervalIntegral.integral_of_le huv,intervalIntegral.integral_of_le huv]
      exact integral_mono_of_nonneg (ae_restrict_of_forall_mem measurableSet_Ioc fun _ _=>by positivity)
        (integrableOn_const measure_Ioc_lt_top.ne) (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht=>by
          have ht' : 0<r+s+t := by linarith [ht.1]
          change ((r+s+t)^2)⁻¹≤4/v^2
          rw [←one_div]
          apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
          nlinarith only [pow_le_pow_left₀ hv.le (show v≤2*(r+s+t) by linarith [ht.1]) 2])
    refine hle.trans ?_
    rw [intervalIntegral.integral_const,smul_eq_mul]
    apply (le_div_iff₀ hv).mpr
    have he : (v-u)*(4/v^2)*v=4*(v-u)/v := by field_simp
    rw [he]
    exact (div_le_iff₀ hv).mpr (by linarith)
  have hl : (∫ s in (0:ℝ)..h,∫ t in u..v,((r+s+t)^2)⁻¹)≤∫ _s in (0:ℝ)..h,4/v := by
    rw [intervalIntegral.integral_of_le hh,intervalIntegral.integral_of_le hh]
    exact integral_mono_of_nonneg (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs=>intervalIntegral.integral_nonneg huv (fun t _=>by positivity))
      (integrableOn_const measure_Ioc_lt_top.ne) (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs=>hinner s hs.1.le)
  exact hl.trans_eq (by rw [intervalIntegral.integral_const,smul_eq_mul]; ring)

end ChaosF.Proofs
