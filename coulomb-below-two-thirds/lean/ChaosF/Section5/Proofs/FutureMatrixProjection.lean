module
public import ChaosF.Section5.Proofs.FutureMatrixSpeed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Filter
open scoped Interval

/-- A uniformly integrable one-dimensional inverse-cube profile. -/
theorem future_matrix_line_integral (d a b : ℝ) (hd : 0<d) (hab : a≤b) :
    (∫ u in a..b,((d+|u|)^3)⁻¹)≤(d^2)⁻¹ := by
  let M := max |a| |b|
  have hM : 0≤M := (abs_nonneg _).trans (le_max_left _ _)
  let g := fun u : ℝ=>((d+|u|)^3)⁻¹
  have hg : Continuous g := by
    unfold g; apply Continuous.inv₀ (by fun_prop); intro u; exact ne_of_gt (by positivity [abs_nonneg u])
  have hsub : Ioc a b⊆Ioc (-M) M := Ioc_subset_Ioc (by linarith [neg_abs_le a,le_max_left |a| |b|]) ((le_abs_self b).trans (le_max_right _ _))
  have h := setIntegral_mono_set (hg.integrableOn_Ioc (μ:=volume)) (ae_of_all _ fun u=>by unfold g; positivity)
    (Eventually.of_forall fun u hu=>hsub hu)
  change (∫ u in a..b,g u)≤_
  rw [intervalIntegral.integral_of_le hab]
  refine h.trans ?_
  rw [← intervalIntegral.integral_of_le (by linarith : -M≤M),← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable (-M) 0) (hg.intervalIntegrable 0 M)]
  have h₁ : (∫ u in (-M)..0,g u)=∫ u in (0:ℝ)..M,((d+u)^3)⁻¹ := by
    calc
      _ = ∫ u in (-M)..0,((d+(-u))^3)⁻¹ := by
        apply intervalIntegral.integral_congr; intro u hu
        rw [uIcc_of_le (by linarith : -M≤0)] at hu
        simp only [g,abs_of_nonpos hu.2]
      _ = _ := by
          change (∫ u in (-M)..0,(fun x : ℝ=>((d+x)^3)⁻¹) (-u))=_
          simpa only [neg_zero,neg_neg] using (intervalIntegral.integral_comp_neg (a:=-M) (b:=(0:ℝ)) (f:=fun x : ℝ=>((d+x)^3)⁻¹))
  have h₂ : (∫ u in (0:ℝ)..M,g u)=∫ u in (0:ℝ)..M,((d+u)^3)⁻¹ := by
    apply intervalIntegral.integral_congr; intro u hu
    rw [uIcc_of_le hM] at hu
    simp only [g,abs_of_nonneg hu.1]
  rw [h₁,h₂]
  exact (add_le_add (future_inv_cube_integral d M hd hM) (future_inv_cube_integral d M hd hM)).trans_eq (by rw [mul_inv]; ring)

/-- Projection along a velocity direction which stays within one quarter
of the issuing velocity gives the sharp path kernel bound. -/
theorem future_matrix_projection {X V : ℝ→Pos} {a b : ℝ}
    (hab : a≤b) (d : ℝ) (hd : 0<d) (v : Pos) (hv : 0<‖v‖)
    (hX : ∀ t∈Icc a b,HasDerivAt X (V t) t)
    (hV : ContinuousOn V (Icc a b))
    (hclose : ∀ t∈Icc a b,‖V t-v‖≤‖v‖/4) :
    (∫ t in a..b,((max d ‖X t‖)^3)⁻¹)≤16/(‖v‖*d^2) := by
  let w := ‖v‖
  let u := w⁻¹ • v
  have hu : ‖u‖=1 := by unfold u; rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hv.ne']
  let f := fun t=>inner ℝ (X t) u
  let f' := fun t=>inner ℝ (V t) u
  have hfd (t : ℝ) (ht : t∈Icc a b) : HasDerivAt f (f' t) t := by simpa only [inner_zero_right,zero_add,f,f'] using HasDerivAt.inner ℝ (hX t ht) (hasDerivAt_const t u)
  have hfc : ContinuousOn f' (Icc a b) := hV.inner continuousOn_const
  have hfl (t : ℝ) (ht : t∈Icc a b) : w/2≤f' t := by
    have hh := abs_real_inner_le_norm (V t-v) u
    rw [hu,mul_one,inner_sub_left] at hh
    have h₁ := neg_abs_le (inner ℝ (V t) u-inner ℝ v u)
    have he : inner ℝ v u=w := by
      unfold u
      rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
      change w⁻¹*w^2=w
      field_simp
    unfold f'
    linarith [hh,h₁,hclose t ht,he]
  have hff : f a≤f b := by
    have hm := monotoneOn_of_deriv_nonneg (convex_Icc a b) (fun t ht=>(hfd t ht).continuousAt.continuousWithinAt)
      (fun t ht=>(hfd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht=>by rw [(hfd t (interior_subset ht)).deriv]; exact (by positivity : 0≤w/2).trans (hfl t (interior_subset ht)))
    exact hm ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab
  let g := fun t : ℝ=>((d+|t|)^3)⁻¹
  have hg : Continuous g := by unfold g; apply Continuous.inv₀ (by fun_prop); intro t; exact ne_of_gt (by positivity [abs_nonneg t])
  have hsub : (∫ t in a..b,g (f t)*f' t)=∫ u in f a..f b,g u := by
    change (∫ t in a..b,(g ∘ f) t*f' t)=_
    apply intervalIntegral.integral_comp_mul_deriv
    · simpa only [uIcc_of_le hab] using hfd
    · simpa only [uIcc_of_le hab] using hfc
    · exact hg
  have hpt (t : ℝ) (ht : t∈Icc a b) : ((max d ‖X t‖)^3)⁻¹≤16/w*(g (f t)*f' t) := by
    have hproj : |f t|≤‖X t‖ := by unfold f; simpa only [hu,mul_one] using abs_real_inner_le_norm (X t) u
    have hds : d+|f t|≤2*max d ‖X t‖ := by linarith [le_max_left d ‖X t‖,hproj.trans (le_max_right d ‖X t‖)]
    have h₁ : ((max d ‖X t‖)^3)⁻¹≤8*g (f t) := by
      have hh := inv_anti₀ (by positivity : 0<(d+|f t|)^3) (pow_le_pow_left₀ (by positivity) hds 3)
      unfold g
      calc
        _ = 8*((2*max d ‖X t‖)^3)⁻¹ := by rw [mul_pow,mul_inv]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hh (by norm_num)
    refine h₁.trans ?_
    have hw : 0<w := hv
    have h₂ : 8≤16/w*f' t := by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hw).mpr
      linarith [hfl t ht]
    calc
      _ ≤ (16/w*f' t)*g (f t) := mul_le_mul_of_nonneg_right h₂ (by unfold g; positivity)
      _ = _ := by ring
  have hXc : ContinuousOn X (Icc a b) := fun t ht=>(hX t ht).continuousAt.continuousWithinAt
  have hI₁ : IntervalIntegrable (fun t=>((max d ‖X t‖)^3)⁻¹) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    apply ContinuousOn.inv₀ ((continuous_const.continuousOn.sup hXc.norm).pow 3)
    intro t ht
    change (max d ‖X t‖)^3≠0
    exact ne_of_gt (by positivity)
  have hI₂ : IntervalIntegrable (fun t=>16/w*(g (f t)*f' t)) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    exact continuousOn_const.mul ((hg.comp_continuousOn (fun t ht=>(hfd t ht).continuousAt.continuousWithinAt)).mul hfc)
  calc
    _ ≤ ∫ t in a..b,16/w*(g (f t)*f' t) := intervalIntegral.integral_mono_on hab hI₁ hI₂ hpt
    _ = 16/w*(∫ u in f a..f b,g u) := by rw [intervalIntegral.integral_const_mul,hsub]
    _ ≤ 16/w*(d^2)⁻¹ := mul_le_mul_of_nonneg_left (future_matrix_line_integral d (f a) (f b) hd hff) (by positivity)
    _ = _ := by unfold w; ring

end ChaosF.Proofs
