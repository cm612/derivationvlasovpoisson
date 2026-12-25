module
public import RieszChaos.ProofsB.InfoData.VariantNormalizedEncounter

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set
open scoped RealInnerProductSpace Interval

/-- Homogeneity at a positive encounter radius. -/
theorem w1_variant_kernel_homogeneous {α r : ℝ} (hr : 0<r) (z : Pos) :
    rieszKernel α (r • z)=r^(-α) • rieszKernel α z := by
  by_cases hz : z=0
  · subst z; simp [rieszKernel_zero]
  · have hcz : r • z≠0 := smul_ne_zero hr.ne' hz
    rw [rieszKernel_of_ne_zero α hcz,rieszKernel_of_ne_zero α hz]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,smul_smul,smul_smul]
    congr 1
    have he : r^(-(1+α))*r=r^(-α) := by
      have H := (Real.rpow_add hr (-(1+α)) 1).symm
      rw [show -(1+α)+1=-α by ring] at H
      rw [←H,Real.rpow_one]
    rw [Real.mul_rpow hr.le (norm_nonneg z)]
    calc
      _=(r^(-(1+α))*r)*‖z‖^(-(1+α)) := by ring
      _=_ := by rw [he]

/-- Transfer the normalized comparison back to any physical crossing
of radius r. The cutoff is exactly inactive throughout the segment.
Both the main term and the exponent error carry r^(1-alpha). -/
theorem w1_variant_scaled_impulse_compare {α ρ r a b : ℝ} {χ : ℝ→ℝ}
    (hχ : VariantTailCutoff χ) (hα : 7/4≤α ∧ α≤2) (hρ : 0≤ρ)
    (hr : 0<r) (ha : 0≤a) (hb : 0≤b) (hcut : 2*ρ≤r/4)
    (A Y : ℝ→Pos)
    (hA : ContinuousOn A (Icc (-a) b)) (hY : ContinuousOn Y (Icc (-a) b))
    (hAb : ∀ u∈Icc (-a) b,‖A u‖≤3)
    (hYb : ∀ u∈Icc (-a) b,(r+|u|)/4≤‖Y u‖) :
    |(∫ u in (-a)..b,(inner ℝ (A u) (variantKernel α ρ χ (Y u))))-
      r^(2-α)*(∫ u in (-a)..b,(inner ℝ (A u) (rieszKernel 2 (Y u))))|≤
      1536*(2-α)*r^(1-α) := by
  let An := fun u : ℝ=>A (r*u)
  let Yn := fun u : ℝ=>r⁻¹ • Y (r*u)
  have hm : MapsTo (fun u : ℝ=>r*u) (Icc (-(a/r)) (b/r)) (Icc (-a) b) := by
    intro u hu
    change -a≤r*u ∧ r*u≤b
    exact ⟨by rw [mul_comm]; exact (div_le_iff₀ hr).mp (by simpa only [neg_div] using hu.1),
      by rw [mul_comm]; exact (le_div_iff₀ hr).mp hu.2⟩
  have hc : Continuous (fun u : ℝ=>r*u) := continuous_const.mul continuous_id
  have hAn : ContinuousOn An (Icc (-(a/r)) (b/r)) := hA.comp hc.continuousOn hm
  have hYn : ContinuousOn Yn (Icc (-(a/r)) (b/r)) := by
    unfold Yn
    exact (continuousOn_const (c:=r⁻¹)).smul (hY.comp hc.continuousOn hm)
  have hAb' (u : ℝ) (hu : u∈Icc (-(a/r)) (b/r)) : ‖An u‖≤3 := hAb _ (hm hu)
  have hYb' (u : ℝ) (hu : u∈Icc (-(a/r)) (b/r)) : (1+|u|)/4≤‖Yn u‖ := by
    unfold Yn
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
    have H := mul_le_mul_of_nonneg_left (hYb _ (hm hu)) (inv_nonneg.mpr hr.le)
    rw [abs_mul,abs_of_pos hr] at H
    convert H using 1
    field_simp
  have H := w1_variant_normal_impulse_compare hα (div_nonneg ha hr.le) (div_nonneg hb hr.le)
    An Yn hAn hYn hAb' hYb'
  have hhom (β : ℝ) (u : ℝ) : rieszKernel β (Y (r*u))=r^(-β) • rieszKernel β (Yn u) := by
    rw [←w1_variant_kernel_homogeneous hr]
    congr 1
    unfold Yn
    rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  have hscale (β : ℝ) :
      (∫ u in (-a)..b,(inner ℝ (A u) (rieszKernel β (Y u))))=
      r^(1-β)*(∫ u in (-(a/r))..(b/r),(inner ℝ (An u) (rieszKernel β (Yn u)))) := by
    have H' := intervalIntegral.integral_comp_mul_left (f:=fun u=>(inner ℝ (A u) (rieszKernel β (Y u))))
      (a:=-(a/r)) (b:=b/r) hr.ne'
    have he₁ : r* -(a/r) = -a := by field_simp
    have he₂ : r*(b/r)=b := by field_simp
    rw [he₁,he₂,smul_eq_mul] at H'
    simp_rw [hhom β,real_inner_smul_right] at H'
    change (∫ u in (-(a/r))..(b/r),r^(-β)*(inner ℝ (An u) (rieszKernel β (Yn u))))=_ at H'
    rw [intervalIntegral.integral_const_mul] at H'
    have he : r*r^(-β)=r^(1-β) := by
      have H := Real.rpow_add hr 1 (-β)
      rw [Real.rpow_one] at H
      simpa only [sub_eq_add_neg] using H.symm
    calc
      _=r*(r⁻¹*(∫ u in (-a)..b,(inner ℝ (A u) (rieszKernel β (Y u))))) := by field_simp
      _=r*(r^(-β)*(∫ u in (-(a/r))..(b/r),(inner ℝ (An u) (rieszKernel β (Yn u))))) := by rw [H']
      _=_ := by rw [←mul_assoc,he]
  have hfar : ∀ u∈Icc (-a) b,variantKernel α ρ χ (Y u)=rieszKernel α (Y u) := by
    intro u hu
    by_cases h : ρ=0
    · rw [h,variantKernel_of_zero_cutoff]
    · exact variantKernel_eq_rieszKernel_of_two_mul_le hχ (lt_of_le_of_ne hρ (Ne.symm h))
        (hcut.trans ((by linarith [abs_nonneg u] : r/4≤(r+|u|)/4).trans (hYb u hu)))
  have he : (∫ u in (-a)..b,(inner ℝ (A u) (variantKernel α ρ χ (Y u))))=
      (∫ u in (-a)..b,(inner ℝ (A u) (rieszKernel α (Y u)))) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (by linarith)] at hu
    change inner ℝ (A u) (variantKernel α ρ χ (Y u))=inner ℝ (A u) (rieszKernel α (Y u))
    rw [hfar u hu]
  rw [he,hscale α,hscale 2,←mul_assoc,←Real.rpow_add hr]
  rw [show 2-α+(1-2)=1-α by ring,←mul_sub,abs_mul,abs_of_nonneg (Real.rpow_nonneg hr.le _)]
  exact (mul_le_mul_of_nonneg_left H (Real.rpow_nonneg hr.le _)).trans_eq (by ring)

end RieszChaos.ProofsB
