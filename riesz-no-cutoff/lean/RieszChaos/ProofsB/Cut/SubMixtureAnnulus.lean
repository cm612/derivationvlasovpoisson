module

public import RieszChaos.ProofsB.Cut.SubMixtureLaw
public import RieszChaos.ProofsB.Cut.SubMixtureDrift
public import RieszChaos.ProofsB.Mid.MidAnnulusMeanReg

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory

set_option maxHeartbeats 700000 in
/-- Joint continuity of the annular centring and of its phase derivative,
using the mixture's own initial probability measure. -/
theorem cut_sub_mix_annulus_mean_reg (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) {N : ℕ} (hN : 1 ≤ N)
    {c B ν : ℝ} (hc : 0 < c) (hcB : c ≤ B) (hν : 0 < ν) :
    let F (q : ℝ × Phase) := midAnnulusMean D.α D.χ c B ν (D.F N) (micClamp D.T q.1) q.2
    Continuous F ∧ (∀ r z, DifferentiableAt ℝ (fun v => F (r,v)) z) ∧
      Continuous (fun q : ℝ × Phase => fderiv ℝ (fun v => F (q.1,v)) q.2) := by
  intro F
  let μ := vlasovMeasure (D.F N) 0
  have h0 : (0:ℝ) ∈ profileTimeInterval D.T := ⟨le_rfl,by linarith [D.hT]⟩
  let : IsProbabilityMeasure μ := D.prob N hN 0 h0
  let Ψ (r : ℝ) (z : Phase) := D.flow.Φ (micClamp D.T r) 0 z
  have hm' : Continuous (fun q : ℝ × Phase => (micClamp D.T q.1,q.2)) :=
    ((micClamp_continuous D.T).comp continuous_fst).prodMk continuous_snd
  have hΨ : Continuous (Function.uncurry Ψ) := by
    change Continuous ((fun q : ℝ × Phase => D.flow.Φ q.1 0 q.2) ∘
      (fun q : ℝ × Phase => (micClamp D.T q.1,q.2)))
    exact D.frame.characteristics.contDiffOn.continuousOn.comp_continuous hm'
      (fun q => ⟨micClamp_mem D.hT _,mem_univ _⟩)
  let K (q : Phase × Phase) := midAnnulusRaw D.α D.χ c B ν q.1 q.2
  have hK : ContDiff ℝ 1 K := mid_annulus_raw_reg D.hα.1 D.hχ hc hcB hν
  obtain ⟨A,hA,HA⟩ := mid_annulus_raw_grad_uniform D.hα.1 D.hχ hc hcB hν
  have hB (q : Phase × Phase) : ‖K q‖ ≤ c^(-D.α) := by
    unfold K
    rw [mid_annulus_raw_factor hc hcB,norm_smul,Real.norm_eq_abs]
    have h := D.hχ.mem_Icc (show 0 ≤ ‖q.1.2-q.2.2‖/ν from div_nonneg (norm_nonneg _) hν.le)
    rw [abs_of_nonneg (by linarith [h.2])]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [h.1])).trans
      (mid_annulus_space_norm D.hα.pos.le D.hχ hc hcB _)
  obtain ⟨hFc,hFd,hFgc⟩ := mid_fixedlaw_reg (μ := μ) Ψ hΨ K hK hB HA
  have he (q : ℝ × Phase) : F q = ∫ w, K (q.2,Ψ q.1 w) ∂μ := by
    let r := micClamp D.T q.1
    have hr := micClamp_mem D.hT q.1
    let V (w : Phase) := K (q.2,w)
    have hV : Measurable V := hK.continuous.measurable.comp (measurable_const.prodMk measurable_id)
    exact (cut_sub_mix_law_row D hm hN h0 hr V hV).symm
  refine ⟨hFc.congr (fun q => (he q).symm),?_,?_⟩
  · intro r z
    simp_rw [he]
    exact hFd r z
  · simp_rw [he]
    exact hFgc

end RieszChaos.ProofsB
