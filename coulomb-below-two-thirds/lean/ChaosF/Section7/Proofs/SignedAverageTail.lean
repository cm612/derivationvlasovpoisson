module

public import ChaosF.Section7.Proofs.SignedConditionalLaplace

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory
open scoped ENNReal

/-- Pass uniform fixed-colour tails to a bound on the average over
colours. The small exceptional fraction of colours pays the bounded
maximum. This avoids needing a nontruncated conditional mgf on bad
first-colour arrays. -/
theorem signed_average_bounded_tail {Ω C : Type*} [MeasurableSpace Ω] [MeasurableSpace C]
    (μ : Measure Ω) [SFinite μ] (ρ : Measure C) [IsProbabilityMeasure ρ]
    (G : Set Ω) (hG : MeasurableSet G)
    (F : Ω → C → ℝ≥0∞) (hF : Measurable (Function.uncurry F))
    (T M ε δ : ℝ≥0∞) (hδ : δ ≠ 0) (hδtop : δ ≠ ∞)
    (hcap : ∀ x∈G, ∀ c, F x c ≤ M)
    (htail : ∀ c, μ (G ∩ {x | T < F x c}) ≤ ε) :
    μ (G ∩ {x | T+M*δ < ∫⁻ c, F x c ∂ρ}) ≤ ε/δ := by
  let Bad : Set (Ω × C) := {p | T < F p.1 p.2}
  have hBad : MeasurableSet Bad := measurableSet_lt measurable_const hF
  let B := fun x => ρ ((fun c => (x,c)) ⁻¹' Bad)
  have hBm : Measurable B := measurable_measure_prodMk_left hBad
  have hE : ∫⁻ x in G, B x ∂μ ≤ ε := by
    have hMass : (∫⁻ x in G, B x ∂μ) =
        ∫⁻ c, (μ.restrict G) ((fun x => (x,c)) ⁻¹' Bad) ∂ρ := by
      unfold B
      rw [← Measure.prod_apply hBad,Measure.prod_apply_symm hBad]
    rw [hMass]
    refine (lintegral_mono (fun c => ?_)).trans_eq (show (∫⁻ _c, ε ∂ρ) = ε from by simp)
    rw [Measure.restrict_apply' hG,inter_comm]
    exact htail c
  have hpt (x) (hx : x∈G) : ∫⁻ c, F x c ∂ρ ≤ T+M*B x := by
    let A := (fun c => (x,c)) ⁻¹' Bad
    have hAm : MeasurableSet A := (measurable_const.prodMk measurable_id) hBad
    have hsingle (c : C) : F x c ≤ T+A.indicator (fun _ => M) c := by
      by_cases h : c∈A
      · rw [indicator_of_mem h]
        exact (hcap x hx c).trans (le_add_self)
      · rw [indicator_of_notMem h,add_zero]
        exact le_of_not_gt h
    refine (lintegral_mono hsingle).trans_eq ?_
    rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
      lintegral_indicator hAm,lintegral_const,Measure.restrict_apply_univ]
  have hsub : {x | T+M*δ < ∫⁻ c, F x c ∂ρ} ≤ᵐ[μ.restrict G] {x | δ ≤ B x} := by
    filter_upwards [ae_restrict_mem hG] with x hx hx'
    by_contra! h
    have hl : T+M*B x ≤ T+M*δ := by gcongr
    exact hx'.not_ge ((hpt x hx).trans hl)
  rw [inter_comm,←Measure.restrict_apply' hG]
  exact (measure_mono_ae hsub).trans
    ((meas_ge_le_lintegral_div hBm.aemeasurable hδ hδtop).trans (by gcongr))

end ChaosF.S7
