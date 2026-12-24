module
public import ChaosF.Section5.Proofs.FutureJointIntegral

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Filter
open scoped ENNReal

/-- Same-side double time integration of the two-time inverse-cube
envelope. A full past interval of length h contributes O(h/d²). -/
theorem future_matrix_time (d h : ℝ) (hd : 0<d) (hh : 0≤h) :
    (∫ t in Ioc 0 h,∫ s in Ioc 0 h,((d+|t-s|)^3)⁻¹)≤h*(d^2)⁻¹ := by
  let f := fun t s : ℝ=>((d+|t-s|)^3)⁻¹
  have hcont (t : ℝ) : Continuous (f t) := by
    unfold f
    apply Continuous.inv₀ (by fun_prop)
    intro s
    exact ne_of_gt (by positivity [abs_nonneg (t-s)])
  have hI (t a b : ℝ) : IntervalIntegrable (f t) volume a b := (hcont t).intervalIntegrable _ _
  have hbound (t : ℝ) (ht : t∈Icc 0 h) : ∫ s in Ioc 0 h,f t s≤(d^2)⁻¹ := by
    rw [← intervalIntegral.integral_of_le hh,← intervalIntegral.integral_add_adjacent_intervals (hI t 0 t) (hI t t h)]
    have h₁ : (∫ s in (0:ℝ)..t,f t s)=∫ s in (0:ℝ)..t,((d+s)^3)⁻¹ := by
      calc
        _ = ∫ s in (0:ℝ)..t,((d+(t-s))^3)⁻¹ := by
          apply intervalIntegral.integral_congr
          intro s hs
          rw [uIcc_of_le ht.1] at hs
          simp only [f,abs_of_nonneg (sub_nonneg.mpr hs.2)]
        _ = _ := by
          rw [intervalIntegral.integral_comp_sub_left (fun s : ℝ=>((d+s)^3)⁻¹) t,sub_self,sub_zero]
    have h₂ : (∫ s in t..h,f t s)=∫ s in (0:ℝ)..(h-t),((d+s)^3)⁻¹ := by
      calc
        _ = ∫ s in t..h,((d+(s-t))^3)⁻¹ := by
          apply intervalIntegral.integral_congr
          intro s hs
          rw [uIcc_of_le ht.2] at hs
          simp only [f,abs_sub_comm t s,abs_of_nonneg (sub_nonneg.mpr hs.1)]
        _ = _ := by
          rw [intervalIntegral.integral_comp_sub_right (fun s : ℝ=>((d+s)^3)⁻¹) t,sub_self]
    rw [h₁,h₂]
    have h₁' := future_inv_cube_integral d t hd ht.1
    have h₂' := future_inv_cube_integral d (h-t) hd (sub_nonneg.mpr ht.2)
    calc
      _ ≤ (2*d^2)⁻¹+(2*d^2)⁻¹ := add_le_add h₁' h₂'
      _ = _ := by rw [mul_inv]; ring
  have hI' : Integrable (fun _ : ℝ=>(d^2)⁻¹) (volume.restrict (Ioc 0 h)) := by
    letI : IsFiniteMeasure (volume.restrict (Ioc (0:ℝ) h)) := Real.isFiniteMeasure_restrict_Ioc _ _
    exact integrable_const _
  have hm := integral_mono_of_nonneg (μ:=volume.restrict (Ioc 0 h))
    (f:=fun t=>∫ s in Ioc 0 h,f t s)
    (Eventually.of_forall fun t=>integral_nonneg fun s=>by unfold f; positivity) hI'
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht=>hbound t (Ioc_subset_Icc_self ht))
  refine hm.trans_eq ?_
  rw [setIntegral_const,smul_eq_mul,Measure.real_def,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal hh]

end ChaosF.Proofs
