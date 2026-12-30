module
public import CoulombCutoff.Infra.VP.BoundsParts.FlowTools

@[expose] public section
namespace CoulombCutoff
open Set

/-- Variation equation estimate for the inverse flow. On the
short window t=τ/L, the whole phase derivative differs from the
identity by O(τ) if K=O(L), sufficient for the score comparison. -/
theorem w1_inverse_flow_jet_close {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E] {K : NNReal} {F : ℝ→E→E}
    (hFc : Continuous (Function.uncurry F)) (hFd : ∀ t,Differentiable ℝ (F t))
    (hDF : Continuous fun p : ℝ×E=>fderiv ℝ (F p.1) p.2)
    (hK : ∀ t x,‖fderiv ℝ (F t) x‖≤K)
    {φ : ℝ→ℝ→E→E} (hφ : IsTimeDepFlow F φ)
    (t : ℝ) (ht : 0≤t) (z : E) :
    ‖fderiv ℝ (φ 0 t) z-ContinuousLinearMap.id ℝ E‖≤K*t*Real.exp (K*t) := by
  obtain ⟨D,hD,hder,hdf⟩ := flow_hasFDerivAt_variation_of_continuous hFc hFd hDF hK hφ t z
  have hDb (r : ℝ) : ‖D r‖≤Real.exp (K*|r-t|) := by
    rw [←(hdf r).fderiv]
    exact (flow_fderiv_continuous_bound hFc hFd hDF hK hφ r t).2.2 z
  have hb (r : ℝ) (hr : r∈Ico 0 t) :
      ‖(fderiv ℝ (F r) (φ r t z)).comp (D r)‖≤K*Real.exp (K*t) := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hK r _) ?_ (norm_nonneg _) K.2)
    refine (hDb r).trans (Real.exp_le_exp.mpr ?_)
    have hrt : |r-t|≤t := by rw [abs_of_nonpos (sub_nonpos.mpr hr.2.le)]; linarith [hr.1]
    exact mul_le_mul_of_nonneg_left hrt K.2
  have H := norm_image_sub_le_of_norm_deriv_le_segment'
    (f:=D) (f':=fun r=>(fderiv ℝ (F r) (φ r t z)).comp (D r))
    (C:=(K:ℝ)*Real.exp (K*t)) (a:=0) (b:=t)
    (fun r _=>(hder r).hasDerivWithinAt) hb t ⟨ht,le_rfl⟩
  rw [(hdf 0).fderiv,←hD,norm_sub_rev]
  calc
    _ ≤ (K:ℝ)*Real.exp (K*t)*(t-0) := H
    _ = _ := by ring

/-- Velocity displacement of the inverse characteristic over the
physical interval, using the bounded force only. -/
theorem w1_inverse_velocity_displacement (G : ℝ→Pos→Pos)
    {φ : ℝ→ℝ→Phase→Phase} (hφ : IsTimeDepFlow (vlasovField G) φ)
    (t : ℝ) (ht : 0≤t) (z : Phase) (R : ℝ)
    (hR : ∀ r∈Icc 0 t,∀ x,‖G r x‖≤R) :
    ‖(φ 0 t z).2-z.2‖≤R*t := by
  have hd (r : ℝ) :
      HasDerivAt (fun r=>(φ r t z).2) (G r (φ r t z).1) r := (hφ.deriv t z r).snd
  have H := norm_image_sub_le_of_norm_deriv_le_segment'
      (f:=fun r=>(φ r t z).2) (f':=fun r=>G r (φ r t z).1)
      (C:=R) (a:=0) (b:=t)
      (fun r _=>(hd r).hasDerivWithinAt) (fun r hr=>hR r ⟨hr.1,hr.2.le⟩ _) t ⟨ht,le_rfl⟩
  simpa only [hφ.self,norm_sub_rev,sub_zero] using H

end CoulombCutoff
