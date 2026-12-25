module

public import RieszChaos.ProofsB.InfoGram.LogQuotientVelocityContinuity
public import RieszChaos.ProofsB.ECM1SoftOps

/-! # The velocity score is continuous in the actual parameter slice -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter Metric Topology

set_option maxHeartbeats 650000 in
theorem infoGram_velocity_score_parameter_continuity {T t a M S : ℝ}
    {U : Set ℝ} (ha : a∈U) (ht : t∈softTimeInterval T)
    (hM : 0 ≤ M) (hS : 0 ≤ S)
    (f : ℝ→ℝ→Phase→ℝ) (hf : ∀ η∈U,SoftProfileCoulomb T (f η))
    (hLog : ∀ η∈U,∀ z,|Real.log (f η t z)-Real.log (f a t z)| ≤ M*|η-a|)
    (hLip : ∀ η∈U,∀ z w,‖velocityScore (f η) t z-velocityScore (f η) t w‖ ≤ S*phaseDist z w)
    (z : Phase) :
    ContinuousWithinAt (fun η=>velocityScore (f η) t z) U a := by
  let L (η : ℝ) (v : Pos) := Real.log (f η t (z.1,v))
  have hDiff (η : ℝ) (hη : η∈U) : Differentiable ℝ (L η) := by
    have hh := ((hf η hη).regularity.slice_contDiff t ht).differentiable (by simp)
    exact (hh.comp (fun v=>(hasFDerivAt_prodMk_right z.1 v).differentiableAt)).log
      (fun v=>(SoftProfileCoulomb.positive_at (hf η hη) ht (z.1,v)).ne')
  have hDual (η : ℝ) (hη : η∈U) (v : Pos) :
      fderiv ℝ (L η) v=InnerProductSpace.toDual ℝ Pos (velocityScore (f η) t (z.1,v)) := by
    unfold velocityScore gradient
    rw [if_neg (SoftProfileCoulomb.positive_at (hf η hη) ht (z.1,v)).ne']
    exact ((InnerProductSpace.toDual ℝ Pos).apply_symm_apply _).symm
  have hLD (η : ℝ) (hη : η∈U) (v w : Pos) :
      ‖fderiv ℝ (L η) v-fderiv ℝ (L η) w‖ ≤ S*‖v-w‖ := by
    rw [hDual η hη v,hDual η hη w,← map_sub,LinearIsometryEquiv.norm_map]
    have he : phaseDist (z.1,v) (z.1,w)=‖v-w‖ := by
      unfold phaseDist phaseNorm phaseNormSq
      change Real.sqrt (‖z.1-z.1‖^2+‖v-w‖^2)=_
      simp [Real.sqrt_sq (norm_nonneg (v-w))]
    rw [← he]
    exact hLip η hη _ _
  have hEstimate (η : ℝ) (hη : η∈U) (r : ℝ) (hr : 0 < r) :
      ‖velocityScore (f η) t z-velocityScore (f a) t z‖ ≤
      2*(M*|η-a|)/r+(2*S)*r := by
    have hJ (v : Pos) :
        fderiv ℝ (fun q=>L η q-L a q) v=fderiv ℝ (L η) v-fderiv ℝ (L a) v :=
      ((hDiff η hη v).hasFDerivAt.sub (hDiff a ha v).hasFDerivAt).fderiv
    apply infoGram_log_quotient_velocity_continuity z hr (by positivity) (by positivity)
      (SoftProfileCoulomb.positive_at (hf a ha) ht z)
      (SoftProfileCoulomb.positive_at (hf η hη) ht z)
      (fun v _=>hDiff η hη v) (fun v _=>hDiff a ha v) (fun v _=>hLog η hη _)
    intro J v hv
    change ‖fderiv ℝ (fun q=>L η q-L a q) v-fderiv ℝ (fun q=>L η q-L a q) z.2‖ ≤ _
    rw [hJ v,hJ z.2,sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans (by linarith [hLD η hη v z.2,hLD a ha v z.2])
  rw [ContinuousWithinAt,tendsto_iff_norm_sub_tendsto_zero]
  apply tendsto_order.2
  constructor
  · intro u hu
    exact Filter.Eventually.of_forall fun η=>hu.trans_le (norm_nonneg _)
  · intro ε hε
    let r := ε/(4*(1+2*S))
    have hr : 0 < r := by dsimp [r]; positivity
    have hKr : (2*S)*r ≤ ε/4 := by
      have H : r*(4*(1+2*S))=ε := by dsimp [r]; field_simp <;> ring
      nlinarith [hr.le]
    have hTend : Tendsto (fun η : ℝ=>2*(M*|η-a|)/r) (𝓝[U] a) (𝓝 0) := by
      have H : Continuous (fun η : ℝ=>2*(M*|η-a|)/r) := by fun_prop
      simpa only [sub_self,abs_zero,mul_zero,zero_div] using (H.continuousAt (x:=a)).tendsto.mono_left (nhdsWithin_le_nhds (s:=U))
    filter_upwards [self_mem_nhdsWithin,hTend (gt_mem_nhds (show 0 < ε/2 by positivity))] with η hη hn
    have h := hEstimate η hη r hr
    change 2*(M*|η-a|)/r < ε/2 at hn
    linarith

end RieszChaos.ProofsB
