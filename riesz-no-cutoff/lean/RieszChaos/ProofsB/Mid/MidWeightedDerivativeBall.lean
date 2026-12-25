module

public import RieszChaos.ProofsB.Mid.MidWeightedDerivativeTime
public import RieszChaos.ProofsB.N2.N2TimePair

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set
open scoped Interval ENNReal
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 250000

/-- Physical spatial derivative ball impulse with single-velocity
variation clock u and the exact force derivative amplitude. -/
noncomputable def midSpatialDerivativeBallImpulse (α : ℝ) (Φ : ℝ→ℝ→Phase→Phase)
    (s L a : ℝ) (p z : Phase) : ℝ :=
  ∫ u in (0:ℝ)..L,({w : Phase | ‖relPos Φ (s+u) s w p‖≤a}).indicator
    (fun _=>u*a^(-1-α)) z

/-- Genuine integrability against the true arbitrary-center initial
force of the derivative ball impulse. This is needed to sum the
already proved weighted derivative shell estimates. -/
theorem mid_derivative_ball_weighted_integrable {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {s L a : ℝ} (hs : s∈Icc 0 T) (hL : 0<L) (hL1 : L≤1) (ha : 0<a) (ζ : Pos) (p : Phase) :
    Integrable (fun z=>‖rieszKernel α (ζ-position z)‖*midSpatialDerivativeBallImpulse α Φ s L a p z)
      (vlasovMeasure f s) := by
  obtain ⟨Ck,hCk,hk⟩ := inddb_mu_kernel_unif hα hbase hframe
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  let μ := vlasovMeasure f s
  haveI : IsProbabilityMeasure μ := hbase.isProbabilityMeasure_vlasovMeasure hframe hs'
  let ν := volume.restrict (Ioc (0:ℝ) L)
  let K (z : Phase) := ‖rieszKernel α (ζ-position z)‖
  let E : ℝ→Set Phase := fun u=>{z : Phase | ‖relPos Φ (s+clamp01 L u) s z p‖≤a}
  let J (u : ℝ) (z : Phase) := (E u).indicator (fun _=>clamp01 L u*a^(-1-α)) z
  have hEm : MeasurableSet {q : ℝ×Phase | q.2∈E q.1} :=
    measurableSet_visit_clamped_joint hframe hs hL.le hL1 p a
  have hEmeas (u : ℝ) : MeasurableSet (E u) := by
    have hm : Measurable (fun z : Phase => (u,z)) := measurable_const.prodMk measurable_id
    have Hm := hEm.preimage hm
    convert Hm using 1
    ext z
    rfl
  have hJm : Measurable (Function.uncurry J) := by
    change Measurable ({q : ℝ×Phase | q.2∈E q.1}.indicator (fun q=>clamp01 L q.1*a^(-1-α)))
    have hC : Measurable (fun q : ℝ×Phase=>clamp01 L q.1*a^(-1-α)) := ((continuous_clamp01 L).measurable.comp measurable_fst).mul measurable_const
    exact hC.indicator hEm
  have hmK : Measurable K :=
    ((RieszChaos.Proofs.pr_rieszKernel_measurable α).comp (measurable_const.sub measurable_fst)).norm
  have hKi : Integrable K μ := by
    refine ⟨hmK.aestronglyMeasurable,?_⟩
    unfold HasFiniteIntegral
    simp only [K,Real.eNorm_eq_ofReal_abs,abs_of_nonneg (norm_nonneg _)]
    exact (hk s hs' ζ).trans_lt ENNReal.ofReal_lt_top
  have hJ0 (u : ℝ) (z : Phase) : 0≤J u z := by
    unfold J
    exact indicator_nonneg (fun _ _=>mul_nonneg (clamp01_mem hL.le u).1 (Real.rpow_nonneg ha.le _)) _
  have hJb (u : ℝ) (z : Phase) : J u z≤L*a^(-1-α) := by
    unfold J
    by_cases hz : z∈E u
    · rw [indicator_of_mem hz]
      exact mul_le_mul_of_nonneg_right (clamp01_mem hL.le u).2 (Real.rpow_nonneg ha.le _)
    · rw [indicator_of_notMem hz]; positivity
  have hν : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  let H (q : ℝ×Phase) := J q.1 q.2*K q.2
  have hHi : Integrable H (ν.prod μ) := by
    have hb := (integrable_const (L*a^(-1-α)) : Integrable (fun _ : ℝ=>L*a^(-1-α)) ν).mul_prod hKi
    refine hb.mono' (hJm.mul (hmK.comp measurable_snd)).aestronglyMeasurable (ae_of_all _ fun q=>?_ )
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hJ0 _ _) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hJb _ _) (norm_nonneg _)
  have hEq (z : Phase) :
      (∫ u in (0:ℝ)..L,({z : Phase | ‖relPos Φ (s+u) s z p‖≤a}).indicator (fun _=>u*a^(-1-α)) z)=∫ u,J u z ∂ν := by
    rw [intervalIntegral.integral_of_le hL.le]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    simp [J,E,Set.indicator,clamp01_eq_of_mem_Ioc hu]
  have he : (fun z=>K z*midSpatialDerivativeBallImpulse α Φ s L a p z)=(fun z=>∫ u,H (u,z) ∂ν) := by
    funext z
    rw [midSpatialDerivativeBallImpulse,hEq,show (fun u=>H (u,z))=(fun u=>J u z*K z) from rfl,integral_mul_const,mul_comm]
  change Integrable (fun z=>K z*midSpatialDerivativeBallImpulse α Φ s L a p z) μ
  rw [he]
  exact hHi.integral_prod_right

end RieszChaos.ProofsB
