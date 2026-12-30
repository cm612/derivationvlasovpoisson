module
public import RieszChaos.ProofsB.Mid.MidFixedLawReg
public import RieszChaos.ProofsB.Mid.MidAnnulusRawGrad
public import RieszChaos.ProofsB.Mid.MidActualAClamped
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs MeasureTheory Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
/-- Joint continuity and phase derivative continuity of the actual
physical mean, by transport to the fixed initial law. -/
theorem mid_annulus_mean_reg {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : 1<α) (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) {c B ν : ℝ} (hc : 0<c) (hcB : c≤B) (hν : 0<ν) :
    let F (q : ℝ×Phase) := midAnnulusMean α χ c B ν f (micClamp T q.1) q.2
    Continuous F ∧
    (∀ r z,DifferentiableAt ℝ (fun v=>F (r,v)) z) ∧
    Continuous (fun q : ℝ×Phase=>fderiv ℝ (fun v=>F (q.1,v)) q.2) := by
  intro F
  let μ := vlasovMeasure f 0
  have h0 : (0:ℝ)∈profileTimeInterval T := ⟨le_rfl,by linarith [hb.hT]⟩
  haveI : IsProbabilityMeasure μ := hb.isProbabilityMeasure_vlasovMeasure hframe h0
  let Ψ (r : ℝ) (z : Phase) := Φ (micClamp T r) 0 z
  have hm : Continuous (fun q : ℝ×Phase=>(micClamp T q.1,q.2)) :=
    ((micClamp_continuous T).comp continuous_fst).prodMk continuous_snd
  have hΨ : Continuous (Function.uncurry Ψ) := by
    change Continuous ((fun q : ℝ×Phase=>Φ q.1 0 q.2) ∘ (fun q : ℝ×Phase=>(micClamp T q.1,q.2)))
    exact hframe.characteristics.contDiffOn.continuousOn.comp_continuous hm (fun q=>⟨micClamp_mem hb.hT _,mem_univ _⟩)
  let K (q : Phase×Phase) := midAnnulusRaw α χ c B ν q.1 q.2
  have hK : ContDiff ℝ 1 K := mid_annulus_raw_reg hα hχ hc hcB hν
  obtain ⟨D,hD,HD⟩ := mid_annulus_raw_grad_uniform hα hχ hc hcB hν
  have hB (q : Phase×Phase) : ‖K q‖≤c^(-α) := by
    unfold K
    rw [mid_annulus_raw_factor hc hcB,norm_smul,Real.norm_eq_abs]
    have h := hχ.mem_Icc (show 0≤‖q.1.2-q.2.2‖/ν by positivity)
    rw [abs_of_nonneg (by linarith [h.2])]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [h.1])).trans
      (mid_annulus_space_norm (by linarith [hα] : 0≤α) hχ hc hcB _)
  obtain ⟨hFc,hFd,hFgc⟩ := mid_fixedlaw_reg (μ:=μ) Ψ hΨ K hK hB HD
  have he (q : ℝ×Phase) : F q=∫ w,K (q.2,Ψ q.1 w) ∂μ := by
    let r := micClamp T q.1
    have hr : r∈profileTimeInterval T := micClamp_mem hb.hT _
    have hmp : MeasurePreserving (Φ r 0) μ (vlasovMeasure f r) := hframe.pushes_measure r hr
    let V (w : Phase) := K (q.2,w)
    have hVm : Measurable V := hK.continuous.measurable.comp (measurable_const.prodMk measurable_id)
    have H : (∫ w,V (Φ r 0 w) ∂μ)=∫ w,V w ∂(vlasovMeasure f r) := by
      rw [←hmp.map_eq,integral_map hmp.measurable.aemeasurable hVm.aestronglyMeasurable]
    change (∫ w,f r w • V w)=∫ w,V (Φ r 0 w) ∂μ
    rw [H]
    exact (densityPackage_vlasov_integral hb.toC2 hr V).symm
  refine ⟨hFc.congr (fun q=>(he q).symm),?_,?_⟩
  · intro r z
    simp_rw [he]
    exact hFd r z
  · simp_rw [he]
    exact hFgc
end RieszChaos.ProofsB
