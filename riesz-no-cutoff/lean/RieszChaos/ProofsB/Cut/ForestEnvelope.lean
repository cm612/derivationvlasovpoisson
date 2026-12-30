module

public import RieszChaos.ProofsB.Cut.ChartDecay

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal

theorem cut_forest_envelope {ρ : Phase → ℝ} (hm : Measurable ρ)
    {W : Pos → ℝ≥0∞} (hw : Measurable W) [SFinite (volume.withDensity W)]
    (hρ : ∀ z, ENNReal.ofReal (ρ z) ≤ W (velocity z)) :
    oneParticleMeasure ρ ≤ volume.prod (volume.withDensity W) := by
  refine Measure.le_intro fun B hB _ => ?_
  let f := B.indicator (fun _ => (1:ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator hB
  have h := cut_chart_velocity hm hw hρ hf
  have hl := lintegral_prod_symm (μ := (volume : Measure Pos)) (ν := volume.withDensity W)
    f hf.aemeasurable
  have h' := h.trans_eq hl.symm
  simpa only [f,lintegral_indicator hB,setLIntegral_one] using h'

theorem cut_forest_ordinary_envelope (D : CutTrial) (hf : BaseProfile D.α D.T D.g)
    (hF : ∀ N, D.F N = D.g) :
    ∃ (C : ℝ) (ν : Measure Pos), 0 ≤ C ∧ IsFiniteMeasure ν ∧
      ν ≤ ENNReal.ofReal C • (volume : Measure Pos) ∧
      ∀ N : ℕ, 1 ≤ N → ∀ s ∈ Icc 0 D.T, vlasovMeasure (D.F N) s ≤ volume.prod ν := by
  obtain ⟨C,hC,hW⟩ := cut_chart_ordinary_weight D hf hF
  let ν := (volume : Measure Pos).withDensity (cut_chart_weight C)
  letI hν : IsFiniteMeasure ν := cut_chart_weight_finite C
  refine ⟨C,ν,hC,hν,?_,?_⟩
  · rw [← withDensity_const]
    exact withDensity_mono (ae_of_all _ (cut_chart_weight_bound hC))
  · intro N hn s hs
    have h : s ∈ profileTimeInterval D.T := ⟨hs.1,by linarith [hs.2]⟩
    exact cut_forest_envelope (D.meas N hn s h) (cut_chart_weight_meas C) (hW N s hs)

end RieszChaos.ProofsB
