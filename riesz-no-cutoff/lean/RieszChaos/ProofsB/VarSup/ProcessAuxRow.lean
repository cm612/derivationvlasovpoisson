module

public import RieszChaos.Proofs.BeApplyCent

/-! # Testing a profile at an auxiliary Riesz exponent (TeX 648–666) -/

@[expose] public section
namespace RieszChaos.ProofsB

open Filter MeasureTheory Set RieszChaos.Proofs
open scoped ENNReal Topology

private theorem process_aux_row {β α T : ℝ} {f : ℝ → Phase → ℝ} (h : BaseProfile β T f)
    (hα : IsRieszExponent α) :
    ∃ CK : ℝ≥0∞, CK ≠ ⊤ ∧ ∀ s ∈ profileTimeInterval T, ∀ x : Pos,
      ∫⁻ w, ENNReal.ofReal ‖rieszKernel α (x - w.1)‖ ∂(vlasovMeasure f s) ≤ CK := by
  obtain ⟨c, hc, hw⟩ := bk_weight h
  refine ⟨c * ((∫⁻ y, ENNReal.ofReal (pr_q α y)) + ∫⁻ y, ENNReal.ofReal (bkA y)), ?_, ?_⟩
  · refine ENNReal.mul_ne_top hc.ne (ENNReal.add_ne_top.2 ⟨?_, ?_⟩)
    · exact (pr_q_integrable hα).lintegral_lt_top.ne
    · exact bkA_integral_lt_top.ne
  · intro s hs x
    have hm : Measurable (fun u : Pos => ENNReal.ofReal ‖rieszKernel α u‖) :=
      (pr_rieszKernel_measurable α).norm.ennreal_ofReal
    refine (hw s hs _ hm x).trans ?_
    gcongr
    have := pr_row_yintegral hα zero_le_one x
    simpa [bkA] using this

/-- The exponent of the convolution need not be the exponent in the dynamics. -/
theorem varSup_aux_row {β α T : ℝ} {f : ℝ → Phase → ℝ} (h : BaseProfile β T f) (hα : IsRieszExponent α) :
    ∃ Kr : ℝ, 0 ≤ Kr ∧ ∀ s ∈ profileTimeInterval T, ∀ x : Pos,
      Integrable (fun w : Phase => ‖rieszKernel α (w.1 - x)‖) (vlasovMeasure f s) ∧
      ∫ w, ‖rieszKernel α (w.1 - x)‖ ∂(vlasovMeasure f s) ≤ Kr := by
  obtain ⟨CK, hCK, hrow⟩ := process_aux_row h hα
  refine ⟨CK.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro s hs x
  have hm : AEStronglyMeasurable (fun w : Phase => ‖rieszKernel α (w.1 - x)‖)
      (vlasovMeasure f s) :=
    ((pr_rieszKernel_measurable α).comp (measurable_fst.sub measurable_const)).norm.aestronglyMeasurable
  have hw := hrow s hs x
  have e : ∀ w : Phase, ‖rieszKernel α (w.1 - x)‖ = ‖rieszKernel α (x - w.1)‖ :=
    fun w => be_K_norm_comm α w.1 x
  have hw' : ∫⁻ w, ENNReal.ofReal ‖rieszKernel α (w.1 - x)‖ ∂(vlasovMeasure f s) ≤ CK := by
    simpa only [e] using hw
  exact be_integral_le_of_lintegral (fun w => norm_nonneg _) hm hCK hw'

end RieszChaos.ProofsB
