module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The time logarithm in the same-velocity-ball diagonal estimate -/

@[expose] public section
namespace RieszChaos.Proofs
open Set MeasureTheory
open scoped Interval

theorem dense_diagonal_time_exact (d r t : ℝ) (hd : 0<d) (hr : 0<r) (ht : 0≤t) :
    (∫ h in 0..t, (d+h*r)⁻¹) = (Real.log (d+t*r)-Real.log d)/r := by
  let F := fun h : ℝ => Real.log (d+h*r)/r
  have hd' (h : ℝ) (hh : h ∈ uIcc 0 t) : 0<d+h*r := by
    rw [uIcc_of_le ht] at hh
    exact add_pos_of_pos_of_nonneg hd (mul_nonneg hh.1 hr.le)
  have hder (h : ℝ) (hh : h ∈ uIcc 0 t) : HasDerivAt F (d+h*r)⁻¹ h := by
    have hlin : HasDerivAt (fun h : ℝ=>d+h*r) r h := by
      simpa only [id_eq,one_mul] using ((hasDerivAt_id h).mul_const r).const_add d
    have H := (hlin.log (hd' h hh).ne').div_const r
    convert H using 1
    field_simp
    <;> ring
  have hcont : ContinuousOn (fun h : ℝ=>(d+h*r)⁻¹) (uIcc 0 t) :=
    (continuous_const.add (continuous_id.mul continuous_const)).continuousOn.inv₀
      (fun h hh=>(hd' h hh).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable]
  dsimp [F]
  rw [zero_mul,add_zero,sub_div]

/-- With the paper's deletion scale d=m⁻⁴ the time contribution costs
only log m, with a single inverse relative speed, integrable in dimension
three on a velocity ball. -/
theorem dense_diagonal_time_log (m r t : ℝ) (hm : 2≤m)
    (hr : 0<r) (hr' : r≤4) (ht : 0≤t) (ht' : t≤1) :
    (∫ h in 0..t, ((m^4)⁻¹+h*r)⁻¹) ≤ 7*Real.log m/r := by
  have hm0 : 0<m := by linarith only [hm]
  let d := (m^4)⁻¹
  have hd : 0<d := by dsimp [d]; positivity
  change (∫ h in 0..t, (d+h*r)⁻¹) ≤ _
  rw [dense_diagonal_time_exact d r t hd hr ht,← Real.log_div
    (add_pos_of_pos_of_nonneg hd (mul_nonneg ht hr.le)).ne' hd.ne']
  apply div_le_div_of_nonneg_right _ hr.le
  have hd₁ : d≤1 := by
    dsimp [d]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith only [hm]))
  have htR : t*r≤4 := (mul_le_of_le_one_left hr.le ht').trans hr'
  have hA : (d+t*r)/d ≤ m^7 := by
    calc
      _ ≤ 5/d := div_le_div_of_nonneg_right (by linarith only [hd₁,htR]) hd.le
      _ = 5*m^4 := by dsimp [d]; rw [div_eq_mul_inv,inv_inv]
      _ ≤ m^7 := by
        rw [show (7:ℕ)=3+4 by norm_num,pow_add]
        have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hm 3
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact (by norm_num : (5:ℝ)≤2^3).trans h
  have h := Real.log_le_log (div_pos (add_pos_of_pos_of_nonneg hd (mul_nonneg ht hr.le)) hd) hA
  simpa only [Real.log_pow,Nat.cast_ofNat] using h

end RieszChaos.Proofs
