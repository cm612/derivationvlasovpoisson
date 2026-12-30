module

public import RieszChaos.ProofsB.Cut.MixEnvelope
public import RieszChaos.ProofsB.Cut.SourceMixtureInputs

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory
open scoped ENNReal

theorem cut_source_mixture_envelope_of_score
    (h : ∀ D : CutTrial, CutMixture D.α D.T D.g D.flow.Φ D.F →
      (∀ N, D.a N = velocityScore (D.F N)) →
      ∃ M ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ t ∈ profileTimeInterval D.T, ∀ z,
        ‖D.a N t z‖ ≤ M*(N:ℝ)^((1:ℝ)/200)) : cut_source_mixture_envelope := by
  intro D hm ha
  obtain ⟨M,hM,H⟩ := h D hm ha
  obtain ⟨K,hK,hW⟩ := cut_mix_chart_weight D hm
  obtain ⟨B,_,hB⟩ := cut_mix_density_decay D hm 0
  let W := cut_chart_weight K
  let _ : IsFiniteMeasure ((volume : Measure Pos).withDensity W) := cut_chart_weight_finite K
  have hfin : (∫⁻ v : Pos, W v) ≠ ⊤ := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ]
    exact measure_ne_top _ _
  refine ⟨2*M, (∫⁻ v : Pos, W v).toReal, 1, W,by positivity,ENNReal.toReal_nonneg,
    zero_le_one,cut_chart_weight_meas K,by rw [ENNReal.ofReal_toReal hfin],?_⟩
  filter_upwards [H,eventually_ge_atTop (1:ℕ)] with N H hN
  intro s hs μ
  have ht := profileTimeInterval_subset hs
  let _ : IsProbabilityMeasure μ := D.prob N hN s ht
  have h1 : MemLp (fun _ : Phase => (1:ℝ)) 2 μ := memLp_const 1
  refine ⟨fun _ => 1,measurable_const,fun _ => le_rfl,
    fun z => (hB N s ht z).1, ?_,?_,h1,?_⟩
  · simpa only [one_pow,mul_one] using hW N s hs
  · intro z w
    have hb := add_le_add (H s ht z) (H s ht w)
    simpa only [mul_one,two_mul,add_mul] using (norm_sub_le _ _).trans hb
  · rw [eLpNorm_const (1:ℝ) (by norm_num) (NeZero.ne μ), measure_univ, ENNReal.one_rpow, mul_one]
    norm_num

end RieszChaos.ProofsB
