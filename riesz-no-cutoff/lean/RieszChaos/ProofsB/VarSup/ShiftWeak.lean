module

public import RieszChaos.Infra.TV
public import Mathlib.MeasureTheory.Measure.Portmanteau

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace RieszChaos.ProofsB

/-- A measurable observable sends total variation convergence to weak convergence of its laws. -/
theorem varSup_shift_weak {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [TopologicalSpace Y] [OpensMeasurableSpace Y]
    (ν : ℕ → Measure X) (η : Measure X) [∀ n, IsProbabilityMeasure (ν n)]
    [IsProbabilityMeasure η]
    (h : Tendsto (fun n => tvDistPaper (ν n) η) atTop (𝓝 0))
    (f : X → Y) (hf : Measurable f) :
    Tendsto (β := ProbabilityMeasure Y) (fun n => (⟨(ν n).map f, (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance⟩ :
      ProbabilityMeasure Y)) atTop
      (nhds (X := ProbabilityMeasure Y)
        ⟨η.map f, (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance⟩) := by
  apply tendsto_of_forall_isOpen_le_liminf'
  intro G hG
  change (η.map f) G ≤ atTop.liminf (fun n => ((ν n).map f) G)
  simp only [Measure.map_apply hf hG.measurableSet]
  let A := f ⁻¹' G
  have hA : MeasurableSet A := hf hG.measurableSet
  have hreal : Tendsto (fun n => (ν n).real A) atTop (𝓝 (η.real A)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h
    rw [Real.dist_eq]
    exact abs_measureReal_sub_le_tvDistPaper (ν n) η A hA
  have hmeasure : Tendsto (fun n => ν n A) atTop (𝓝 (η A)) := by
    have h' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
    change Tendsto (fun n => ENNReal.ofReal ((ν n).real A)) atTop
      (𝓝 (ENNReal.ofReal (η.real A))) at h'
    simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using h'
  change η A ≤ atTop.liminf (fun n => ν n A)
  rw [hmeasure.liminf_eq]

end RieszChaos.ProofsB
