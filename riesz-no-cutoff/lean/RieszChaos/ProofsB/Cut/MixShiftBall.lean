module
public import RieszChaos.ProofsB.Cut.SwcMixField
public import RieszChaos.ProofsB.Cut.MixJetMajorantSecond
public import RieszChaos.ProofsB.Mid.MidEnlargedImpulse

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set Finset
open scoped Interval ENNReal

set_option maxHeartbeats 650000 in
theorem cut_mix_shift_ball (V : CutTrial)
    (hm : CutMixture V.α V.T V.g V.flow.Φ V.F) {N : ℕ} (hN : 1 ≤ N)
    {s L a : ℝ} (hs : s∈Icc 0 V.T) (hL : 0<L) (hL1 : L≤1) (ha : 0<a) (ζ : Pos) (p : Phase) :
    Integrable (fun z=>‖rieszKernel V.α (ζ-position z)‖*midBallImpulse V.α V.flow.Φ s L a p z)
      (vlasovMeasure (V.F N) s) := by
  obtain ⟨Ck,hCk,hk⟩ := cut_swc_mix_kernel_row V hm
  have hs' : s∈profileTimeInterval V.T := ⟨hs.1,by linarith [hs.2]⟩
  let μ := vlasovMeasure (V.F N) s
  haveI : IsProbabilityMeasure μ := V.prob N hN s hs'
  let ν := volume.restrict (Ioc (0:ℝ) L)
  let K (z : Phase) := ‖rieszKernel V.α (ζ-position z)‖
  let E : ℝ→Set Phase := fun u=>{z : Phase | ‖relPos V.flow.Φ (s+clamp01 L u) s z p‖≤a}
  let J (u : ℝ) (z : Phase) := (E u).indicator (fun _=>a^(-V.α)) z
  have hEm : MeasurableSet {q : ℝ×Phase | q.2∈E q.1} :=
    measurableSet_visit_clamped_joint V.frame hs hL.le hL1 p a
  have hEmeas (u : ℝ) : MeasurableSet (E u) := by
    have hm : Measurable (fun z : Phase => (u,z)) := measurable_const.prodMk measurable_id
    have Hm := hEm.preimage hm
    convert Hm using 1
    ext z
    rfl
  have hJm : Measurable (Function.uncurry J) := by
    change Measurable ({q : ℝ×Phase | q.2∈E q.1}.indicator (fun _=>a^(-V.α)))
    exact measurable_const.indicator hEm
  have hmK : Measurable K :=
    ((RieszChaos.Proofs.pr_rieszKernel_measurable V.α).comp (measurable_const.sub measurable_fst)).norm
  have hKi : Integrable K μ := by
    refine ⟨hmK.aestronglyMeasurable,?_⟩
    unfold HasFiniteIntegral
    simp only [K,Real.eNorm_eq_ofReal_abs,abs_of_nonneg (norm_nonneg _)]
    exact (hk N hN s hs ζ).trans_lt ENNReal.ofReal_lt_top
  have hJ0 (u : ℝ) (z : Phase) : 0≤J u z := by unfold J; exact indicator_nonneg (fun _ _=>Real.rpow_nonneg ha.le _) _
  have hJb (u : ℝ) (z : Phase) : J u z≤a^(-V.α) := by
    unfold J
    by_cases hz : z∈E u
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz]; positivity
  have hν : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  let H (q : ℝ×Phase) := J q.1 q.2*K q.2
  have hHi : Integrable H (ν.prod μ) := by
    have hb := (integrable_const (a^(-V.α)) : Integrable (fun _ : ℝ=>a^(-V.α)) ν).mul_prod hKi
    refine hb.mono' (hJm.mul (hmK.comp measurable_snd)).aestronglyMeasurable (ae_of_all _ fun q=>?_ )
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hJ0 _ _) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hJb _ _) (norm_nonneg _)
  have hEq (z : Phase) :
      (∫ u in (0:ℝ)..L,({z : Phase | ‖relPos V.flow.Φ (s+u) s z p‖≤a}).indicator (fun _=>a^(-V.α)) z)=∫ u,J u z ∂ν := by
    rw [intervalIntegral.integral_of_le hL.le]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    simp [J,E,clamp01_eq_of_mem_Ioc hu]
  have he : (fun z=>K z*midBallImpulse V.α V.flow.Φ s L a p z)=(fun z=>∫ u,H (u,z) ∂ν) := by
    funext z
    rw [midBallImpulse,hEq,show (fun u=>H (u,z))=(fun u=>J u z*K z) from rfl,integral_mul_const,mul_comm]
  change Integrable (fun z=>K z*midBallImpulse V.α V.flow.Φ s L a p z) μ
  rw [he]
  exact hHi.integral_prod_right

end RieszChaos.ProofsB
