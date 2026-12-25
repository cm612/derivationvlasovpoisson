module
public import ChaosF.Section4.Proofs.FrameOuterPaths
public import Mathlib.Analysis.ODE.Gronwall

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical Filter Topology
open scoped Interval

/-- Integrate a uniformly bounded error in the likelihood rate. The
score may merely be continuous on the physical interval. -/
theorem frame_integrate_rate_error {T R : ℝ} (hT : 0≤T) (hR : 0≤R)
    (L V Q : ℝ→ℝ) (hL0 : L 0=0) (hLc : ∀ t∈Icc 0 T,HasDerivAt L (V t) t)
    (hQc : ContinuousOn Q (Icc 0 T)) (hErr : ∀ t∈Icc 0 T,|V t-Q t|≤R) :
    ∀ t∈Icc 0 T, |L t|≤|∫ u in (0:ℝ)..t,Q u|+R*t := by
  let q := fun u=>Q (RepulsiveChaos.tpClamp T u)
  have hq : Continuous q := hQc.comp_continuous (RepulsiveChaos.tpClamp_continuous T)
    (RepulsiveChaos.tpClamp_mem hT)
  let P := fun t=>∫ u in (0:ℝ)..t,q u
  have hPd (t : ℝ) : HasDerivAt P (q t) t :=
    intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable _ _)
      hq.aestronglyMeasurable.stronglyMeasurableAtFilter hq.continuousAt
  have hP0 : P 0=0 := by simp [P]
  let H := fun t=>L t-P t
  have hH0 : H 0=0 := by simp [H,hL0,hP0]
  have hHd (t : ℝ) (ht : t∈Icc 0 T) : HasDerivAt H (V t-Q t) t := by
    have he : q t=Q t := by simp only [q,RepulsiveChaos.tpClamp_of_mem ht]
    exact (hLc t ht).sub (he ▸ hPd t)
  intro t ht
  have hb := Convex.norm_image_sub_le_of_norm_deriv_le
    (f:=H) (C:=R) (fun u hu=>(hHd u hu).differentiableAt)
    (fun u hu=>by rw [(hHd u hu).deriv,Real.norm_eq_abs]; exact hErr u hu)
    (convex_Icc 0 T) (show (0:ℝ)∈Icc 0 T from ⟨le_rfl,hT⟩) ht
  rw [hH0,sub_zero,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ht.1] at hb
  have hPt : P t=∫ u in (0:ℝ)..t,Q u := by
    apply intervalIntegral.integral_congr
    intro u hu
    have hu' : u∈Icc 0 t := by simpa [uIcc_of_le ht.1] using hu
    exact congrArg Q (RepulsiveChaos.tpClamp_of_mem ⟨hu'.1,hu'.2.trans ht.2⟩)
  calc |L t| = |H t+P t| := by dsimp [H]; rw [sub_add_cancel]
    _ ≤ |H t|+|P t| := abs_add_le _ _
    _ ≤ _ := by rw [hPt]; linarith

/-- Integral Gronwall with the likelihood scale p, preserving a
constant independent of the stopping threshold. -/
theorem frame_stop_gronwall {T S p A C : ℝ} (hS : S∈Icc 0 T)
    (hp : 0<p) (hA : 0≤A) (hC : 0<C)
    (L : ℝ→ℝ) (hL : ContinuousOn L (Icc 0 T))
    (h : ∀ t∈Icc 0 S, |L t|≤A*p+C*(∫ u in (0:ℝ)..t,p+max 0 (L u))) :
    ∀ t∈Icc 0 S, |L t|≤((A+1)*Real.exp (C*T))*p := by
  let q := fun u=>p+|L (RepulsiveChaos.tpClamp T u)|
  have hq : Continuous q := continuous_const.add
    ((hL.comp_continuous (RepulsiveChaos.tpClamp_continuous T)
      (RepulsiveChaos.tpClamp_mem (hS.1.trans hS.2))).abs)
  have hq0 (u : ℝ) : 0≤q u := add_nonneg hp.le (abs_nonneg _)
  let H := fun t=>(A+1)*p+C*(∫ u in (0:ℝ)..t,q u)
  have hHd (t : ℝ) : HasDerivAt H (C*q t) t := by
    have hi : HasDerivAt (fun y=>∫ u in (0:ℝ)..y,q u) (q t) t :=
      intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable _ _)
        hq.aestronglyMeasurable.stronglyMeasurableAtFilter hq.continuousAt
    convert (hasDerivAt_const t ((A+1)*p)).add (hi.const_mul C) using 1 <;> simp [H,Pi.add_apply]
  have hH0 : H 0=(A+1)*p := by simp [H]
  have hHnn (t : ℝ) (ht : 0≤t) : 0≤H t :=
    add_nonneg (by positivity) (mul_nonneg hC.le (intervalIntegral.integral_nonneg ht (fun u _=>hq0 u)))
  have hLbound (t : ℝ) (ht : t∈Icc 0 S) : p+|L t|≤H t := by
    have htT : t∈Icc 0 T := ⟨ht.1,ht.2.trans hS.2⟩
    have hsub : Icc 0 t⊆Icc 0 T := fun u hu=>⟨hu.1,hu.2.trans htT.2⟩
    have hc : ContinuousOn (fun u=>p+max 0 (L u)) (Icc 0 T) :=
      continuousOn_const.add (ContinuousOn.sup continuousOn_const hL)
    have hi : (∫ u in (0:ℝ)..t,p+max 0 (L u))≤∫ u in (0:ℝ)..t,q u := by
      apply intervalIntegral.integral_mono_on ht.1 ((hc.mono hsub).intervalIntegrable_of_Icc ht.1)
        (hq.intervalIntegrable _ _)
      intro u hu
      change p+max 0 (L u)≤q u
      rw [show q u=p+|L u| by simp only [q,RepulsiveChaos.tpClamp_of_mem (hsub hu)] ]
      have hh : max 0 (L u)≤|L u| := max_le (abs_nonneg _) (le_abs_self _)
      linarith
    have hh := h t ht
    have hmul := mul_le_mul_of_nonneg_left hi hC.le
    dsimp [H]
    linarith only [hh,hmul]
  have hG := norm_le_gronwallBound_of_norm_deriv_right_le (f:=H)
    (f':=fun t=>C*q t) (δ:=(A+1)*p) (K:=C) (ε:=0)
    ((continuous_iff_continuousAt.mpr fun t=>(hHd t).continuousAt).continuousOn)
    (fun t _=>(hHd t).hasDerivWithinAt)
    (by rw [hH0,Real.norm_of_nonneg (by positivity)])
    (fun t ht=>by
      have htS : t∈Icc 0 S := ⟨ht.1,ht.2.le⟩
      have hcl : RepulsiveChaos.tpClamp T t=t := RepulsiveChaos.tpClamp_of_mem ⟨ht.1,ht.2.le.trans hS.2⟩
      rw [Real.norm_of_nonneg (mul_nonneg hC.le (hq0 t)),Real.norm_of_nonneg (hHnn t ht.1),add_zero]
      exact mul_le_mul_of_nonneg_left (by simpa only [q,hcl] using hLbound t htS) hC.le)
  intro t ht
  have hb := hG t ht
  rw [Real.norm_of_nonneg (hHnn t ht.1),gronwallBound_ε0,sub_zero] at hb
  calc _ ≤ H t := by linarith only [hLbound t ht,hp]
    _ ≤ ((A+1)*p)*Real.exp (C*t) := hb
    _ ≤ ((A+1)*Real.exp (C*T))*p := by
      have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ht.2.trans hS.2) hC.le)
      nlinarith only [mul_le_mul_of_nonneg_left he (show 0≤(A+1)*p by positivity)]

end ChaosF.Proofs
