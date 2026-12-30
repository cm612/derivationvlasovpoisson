module

public import RieszChaos.ProofsB.Cut.ChartMixed

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory Function S7
open scoped ENNReal

theorem cut_chart_resample {N : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ]
    (j : Fin N) {F : Config N → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ Z, F Z ∂productMeasure μ N) =
      ∫⁻ Z, ∫⁻ z, F (update Z j z) ∂μ ∂productMeasure μ N := by
  let U := fun p : Config N × Phase => update p.1 j p.2
  have hU : Measurable U := rvs_measurable_update j
  have he : Measure.map U ((productMeasure μ N).prod μ) = productMeasure μ N := by
    have h := rvs_map_swap (fun _ => μ) μ j
    rw [show update (fun _ : Fin N => μ) j μ = fun _ => μ from update_eq_self _ _] at h
    exact h
  let : IsProbabilityMeasure (productMeasure μ N) := by unfold productMeasure; infer_instance
  calc
    _ = ∫⁻ Z, F Z ∂Measure.map U ((productMeasure μ N).prod μ) := by rw [he]
    _ = _ := by
      rw [lintegral_map hF hU]
      exact lintegral_prod (F ∘ U) (hF.comp hU).aemeasurable

/-- The velocity envelope is kept as a measure, so the final majorant can
depend on the satellite velocity even when it is unbounded. -/
theorem cut_chart_velocity {ρ : Phase → ℝ} (hm : Measurable ρ)
    {W : Pos → ℝ≥0∞} (hw : Measurable W)
    (hρ : ∀ z : Phase, ENNReal.ofReal (ρ z) ≤ W (velocity z))
    {F : Phase → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, F z ∂oneParticleMeasure ρ) ≤
      ∫⁻ v, ∫⁻ x : Pos, F (x,v) ∂volume ∂(volume.withDensity W) := by
  rw [oneParticleMeasure, lintegral_withDensity_eq_lintegral_mul _ hm.ennreal_ofReal hF,
    phase_lintegral_eq_iterated_symm (hm.ennreal_ofReal.mul hF).aemeasurable]
  have hsec : Measurable (fun v : Pos => ∫⁻ x : Pos, F (x,v) ∂volume) :=
    (hF.comp measurable_swap).lintegral_prod_right'
  rw [lintegral_withDensity_eq_lintegral_mul _ hw hsec]
  refine lintegral_mono fun v => ?_
  have hv : Measurable (fun x : Pos => F (x,v)) := hF.comp (measurable_prodMk_right (y := v))
  simp only [Pi.mul_apply]
  rw [← lintegral_const_mul _ hv]
  exact lintegral_mono fun x => mul_le_mul' (hρ (x,v)) le_rfl

end RieszChaos.ProofsB
