module

public import RieszChaos.ProofsB.Cut.MixFlat
public import RieszChaos.ProofsB.Cut.MixTrialCore

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped ENNReal

set_option maxHeartbeats 620000 in
/-- Package a transported mixture and its generating flow into a trial.
Both the sampling measure and phase score use the mixture. -/
theorem cut_mix_trial {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {F : ℕ → ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hT : 0 < T) (hm : CutMixture α T g Φ F)
    (hΦ : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T g)) Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow}
    (hrow : IsSignScaleRow row) (hd : (row.d:ℝ) ≤ 2-α)
    {S : (N : ℕ) → ℝ → Config N → Config N} (hS : ∀ N, IsRieszParticleFlow α (S N)) :
    ∃ D : CutTrial, D.α = α ∧ D.T = T ∧ D.g = g ∧ D.flow.Φ = Φ ∧ D.F = F ∧
      D.χ = χ ∧ D.row = row ∧ D.S = S ∧
      CutMixture D.α D.T D.g D.flow.Φ D.F ∧ ∀ N, D.a N = velocityScore (D.F N) := by
  let hf : FlatProfile α T g := ⟨hT,hm.nonnegative,hm.classical,hm.schwartz,hm.mass,hm.flat⟩
  let V := CoulombCutoff.vlasovField (RieszChaos.FlatM4.pr_G α T g)
  obtain ⟨_,hDiff,_,K,hK⟩ := RieszChaos.FlatM4.pr_F_facts hα hf
  have hLip : ∀ t, LipschitzWith K (V t) :=
    fun t => CoulombCutoff.lipschitzWith_of_fderiv_bound_of_differentiable hDiff hK t
  have he : Φ = zlgPhi hα hf := CoulombCutoff.timedepFlow_unique hLip hΦ (zlgPhi_spec hα hf).2
  have hchar : IsVlasovCharacteristicFamily α T g Φ := he.symm ▸ (zlgPhi_spec hα hf).1
  have hc : Continuous (fun p : (ℝ × ℝ) × Phase => Φ p.1.1 p.1.2 p.2) :=
    continuous_flow_joint_curried (hΦ.continuous_joint hLip)
  have hflow : IsVlasovFrame α T g Φ := by
    have h0 := RieszChaos.FlatM4.pr_zero_mem_interval hf
    refine ⟨hchar,?_,?_⟩
    · intro t ht
      exact RieszChaos.FlatM4.pr_mp_withDensity
        (RieszChaos.FlatM4.pr_flow_measurePreserving hα hf hΦ t 0)
        (RieszChaos.FlatM4.flat_density_measurable hf ht)
        (fun z => RieszChaos.FlatM4.pr_density_identity hα hf hΦ ht z)
    · intro t ht
      refine RieszChaos.FlatM4.pr_mp_withDensity
        (RieszChaos.FlatM4.pr_flow_measurePreserving hα hf hΦ 0 t)
        (RieszChaos.FlatM4.flat_density_measurable hf h0) (fun w => ?_)
      have h1 := RieszChaos.FlatM4.pr_density_identity hα hf hΦ ht (Φ 0 t w)
      rw [(hchar.composition t ht 0 h0 t ht w).trans (hchar.identity t ht w)] at h1
      exact h1.symm
  exact cut_mix_trial_of_frame hα hT hm hΦ hflow hc.measurable
    (fun t _ => RieszChaos.FlatM4.pr_flow_measurePreserving hα hf hΦ 0 t) hχ hrow hd hS

end RieszChaos.ProofsB
