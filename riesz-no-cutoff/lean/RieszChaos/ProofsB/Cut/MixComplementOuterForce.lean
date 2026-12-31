module

public import RieszChaos.ProofsB.Cut.OuterAnnulusMixRadial
public import RieszChaos.ProofsB.Cut.OuterAnnulusMixForceData
public import RieszChaos.ProofsB.Mid.MidOuterForceUniform
public import RieszChaos.ProofsB.Mid.MidForceSplitMeas

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory

set_option maxHeartbeats 600000 in
theorem cut_mix_complement_outer_force (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    {d : ℝ} (hd : 0 ≤ d) (hdhalf : d < 1/2) (hdα : d ≤ 2-D.α) :
    ∃ C ≥ 0, ∀ N ≥ 1, ∀ s ∈ Icc 0 D.T, ∀ e : ℝ, 0 < e → e ≤ 1 →
      let μ := vlasovMeasure (D.F N) s
      let F := midOuterForce D.α e μ
      (∀ i, ∫ k,F i k ∂μ = 0) ∧
      ∀ i : Phase, (∫ k,‖F i k‖^2 ∂μ) ≤ (C*e^(-1/2+d))^2 := by
  obtain ⟨C,hC,H⟩ := cut_outer_mix_rad_nonneg D hm hd hdhalf (by linarith)
  refine ⟨C,hC,?_⟩
  intro N hN s hs e he he1 μ F
  let _ : IsProbabilityMeasure μ := D.prob N hN s (profileTimeInterval_subset hs)
  obtain ⟨_,_,_,_,hc⟩ := cut_outer_mix_kout_fixed (f := D.F N) (s := s) D.hα he
  refine ⟨fun i => (hc i).2,fun i => ?_⟩
  by_cases hi : Integrable (fun k => ‖F i k‖^2) μ
  · apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).1
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]
    exact H N hN s hs e he he1 i
  · rw [integral_undef hi]
    exact sq_nonneg _

end RieszChaos.ProofsB
