module

public import RieszChaos.ProofsB.Cut.ChartTwo

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Function Filter
open scoped ENNReal

/-- Recombine both velocity envelopes with the law of the retained root. -/
theorem cut_chart_root {N : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ]
    (ν : Measure Pos) [SFinite ν] (i : Fin N)
    {f : Phase × Pos × Pos → ℝ≥0∞} (hf : Measurable f) {C : ℝ≥0∞} :
    (∫⁻ Z, ∫⁻ v, ∫⁻ w, C * f (Z i,v,w) ∂ν ∂ν ∂productMeasure μ N) =
      C * ∫⁻ p, f p ∂μ.prod (ν.prod ν) := by
  let g := fun z : Phase => ∫⁻ q : Pos × Pos, f (z,q) ∂ν.prod ν
  have hg : Measurable g := hf.lintegral_prod_right'
  have he : (∫⁻ Z, g (Z i) ∂productMeasure μ N) = ∫⁻ z, g z ∂μ := by
    have h := measurePreserving_eval (fun _ : Fin N => μ) i
    exact (lintegral_map hg h.measurable).symm.trans (by unfold productMeasure; rw [h.map_eq])
  rw [lintegral_prod f hf.aemeasurable]
  change _ = C * ∫⁻ z, g z ∂μ
  rw [← he, ← lintegral_const_mul _ (show Measurable (fun Z : Config N => g (Z i))
    from hg.comp (measurable_pi_apply i))]
  apply lintegral_congr
  intro Z
  have hm : Measurable (fun q : Pos × Pos => f (Z i,q)) :=
    hf.comp (measurable_const.prodMk measurable_id)
  unfold g
  rw [← lintegral_const_mul _ hm]
  exact (lintegral_prod (fun q : Pos × Pos => C * f (Z i,q)) (measurable_const.mul hm).aemeasurable).symm

end RieszChaos.ProofsB
