module
public import ThermalChaos.Paths.Compare.Forcing
public import Mathlib.Analysis.ODE.Gronwall

@[expose] public section
namespace ThermalChaos.PathsProofs
open ThermalChaos MeasureTheory Set Filter
open scoped Topology
open scoped ENNReal

theorem accumulated_gronwall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (T L : ℝ) (hT : 0<T) (hL : 0≤L) (f df : ℝ→E) (w : ℝ→ℝ)
    (hf : ContinuousOn f (Icc 0 T)) (hdf : ContinuousOn df (Icc 0 T))
    (hw : ContinuousOn w (Icc 0 T)) (hf0 : f 0=0)
    (hd : ∀ t∈Icc 0 T,HasDerivWithinAt f (df t) (Icc 0 T) t)
    (hw0 : ∀ t∈Icc 0 T,0≤w t)
    (hb : ∀ t∈Icc 0 T,‖df t‖≤L*‖f t‖+w t) :
    ∀ t∈Icc 0 T,‖f t‖≤Real.exp (L*T)*(∫ u in Icc 0 T,w u) := by
  let clamp := fun t : ℝ=>min (max 0 t) T
  have hcl : Continuous clamp := (continuous_const.max continuous_id).min continuous_const
  have hclmem (t : ℝ) : clamp t∈Icc 0 T := ⟨le_min (le_max_left _ _) hT.le,min_le_right _ _⟩
  have hcleq (t : ℝ) (ht : t∈Icc 0 T) : clamp t=t := by unfold clamp;rw [max_eq_right ht.1,min_eq_left ht.2]
  let u := fun t=>‖f (clamp t)‖
  have hu : Continuous u := continuous_norm.comp (hf.comp_continuous hcl hclmem)
  have hu0 (t) : 0≤u t := norm_nonneg _
  let F := ∫ x in 0..T,w x
  have hF0 : 0≤F := intervalIntegral.integral_nonneg hT.le hw0
  let U := fun t=>F+L*(∫ x in 0..t,u x)
  have hU0 (t : ℝ) (ht : 0≤t) : 0≤U t := add_nonneg hF0 (mul_nonneg hL (intervalIntegral.integral_nonneg ht (fun x _=>hu0 x)))
  have hpt (t : ℝ) (ht : t∈Icc 0 T) : ‖f t‖≤U t := by
    have hsub : Icc 0 t⊆Icc 0 T := Icc_subset_Icc le_rfl ht.2
    have hdfI : IntervalIntegrable df volume 0 t := (hdf.mono (by rw [uIcc_of_le ht.1];exact hsub)).intervalIntegrable
    have hwI : IntervalIntegrable w volume 0 T := (by rw [uIcc_of_le hT.le];exact hw : ContinuousOn w (uIcc 0 T)).intervalIntegrable
    have hwIt : IntervalIntegrable w volume 0 t := (hw.mono (by rw [uIcc_of_le ht.1];exact hsub)).intervalIntegrable
    have hFTC : (∫ x in 0..t,df x)=f t := by
      rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 (hf.mono hsub) ?_ hdfI,hf0,sub_zero]
      intro x hx
      have hx' : x∈Icc 0 T := ⟨hx.1.le,hx.2.le.trans ht.2⟩
      apply (hd x hx').mono_of_mem_nhdsWithin
      exact Filter.mem_of_superset (mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hx.1 (hx.2.trans_le ht.2))) (fun y hy=>⟨hy.1.le,hy.2.le⟩)
    calc
      _≤∫ x in 0..t,‖df x‖ := by rw [←hFTC];exact intervalIntegral.norm_integral_le_integral_norm ht.1
      _≤∫ x in 0..t,L*u x+w x := by
        apply intervalIntegral.integral_mono_on ht.1 hdfI.norm ((hu.const_mul L).intervalIntegrable _ _ |>.add hwIt)
        intro x hx
        change ‖df x‖≤L*‖f (clamp x)‖+w x
        rw [hcleq x (hsub hx)]
        exact hb x (hsub hx)
      _≤_ := by
        rw [intervalIntegral.integral_add ((hu.const_mul L).intervalIntegrable _ _) hwIt,intervalIntegral.integral_const_mul]
        have hh := intervalIntegral.integral_mono_interval (le_refl (0:ℝ)) ht.1 ht.2
          (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx=>hw0 x ⟨hx.1.le,hx.2⟩) hwI
        unfold U F
        linarith
  have hUder (t : ℝ) : HasDerivAt U (L*u t) t := by
    have hh := intervalIntegral.integral_hasDerivAt_right (hu.intervalIntegrable 0 t)
      (hu.stronglyMeasurableAtFilter volume (𝓝 t)) hu.continuousAt
    exact (hh.const_mul L).const_add F
  have hUcont : Continuous U := continuous_iff_continuousAt.mpr fun t=>(hUder t).continuousAt
  have hbound (t : ℝ) (ht : t∈Ico 0 T) : |L*u t|≤L*|U t|+0 := by
    rw [abs_of_nonneg (mul_nonneg hL (hu0 t)),abs_of_nonneg (hU0 t ht.1),add_zero]
    have hh := hpt t ⟨ht.1,ht.2.le⟩
    apply mul_le_mul_of_nonneg_left _ hL
    simpa only [u,hcleq t ⟨ht.1,ht.2.le⟩] using hh
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le (f:=U) (f':=fun t=>L*u t) (δ:=F) (K:=L) (ε:=0) (a:=0) (b:=T)
    hUcont.continuousOn (fun t _=>(hUder t).hasDerivWithinAt)
    (by simp [U,Real.norm_eq_abs,abs_of_nonneg hF0]) (by simpa only [Real.norm_eq_abs] using hbound)
  intro t ht
  have hh := hgr t ht
  rw [Real.norm_eq_abs,abs_of_nonneg (hU0 t ht.1),sub_zero,gronwallBound_ε0] at hh
  have hE : Real.exp (L*t)≤Real.exp (L*T) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hL)
  apply (hpt t ht).trans (hh.trans ?_)
  have hFe : (∫ u in Icc 0 T,w u)=F := by unfold F;rw [intervalIntegral.integral_of_le hT.le,integral_Icc_eq_integral_Ioc]
  rw [hFe,mul_comm (Real.exp (L*T))]
  exact mul_le_mul_of_nonneg_left hE hF0

end ThermalChaos.PathsProofs
