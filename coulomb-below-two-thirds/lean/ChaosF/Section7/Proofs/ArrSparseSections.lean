module

public import ChaosF.Section7.Proofs.ArrVisitMean

/-! # Conditional product bounds for three labels -/

@[expose] public section
namespace ChaosF.Proofs

open Set MeasureTheory
open scoped ENNReal

theorem arr_sparse_sections {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (E₁ E₂ : Set (Ω × Ω))
    (h₁ : MeasurableSet E₁) (h₂ : MeasurableSet E₂) (G : Set Ω) (hG : MeasurableSet G)
    (a b : ℝ≥0∞) (ha : ∀ x, μ (Prod.mk x ⁻¹' E₁) ≤ a)
    (hb : ∀ x, μ (Prod.mk x ⁻¹' E₂) ≤ b) :
    (Measure.pi fun _ : Fin 3 => μ) {w | (w 0,w 1) ∈ E₁ ∧ (w 2,w 0) ∈ E₂ ∧ w 2 ∈ G} ≤
      a * b * μ G := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => Ω) 2
  let A : Set (Ω × (Fin 2 → Ω)) :=
    {p | (p.2 0,p.2 1) ∈ E₁ ∧ (p.1,p.2 0) ∈ E₂ ∧ p.1 ∈ G}
  have hzero : Measurable (fun p : Ω × (Fin 2 → Ω) => p.2 0) :=
    (measurable_pi_apply 0).comp measurable_snd
  have hone : Measurable (fun p : Ω × (Fin 2 → Ω) => p.2 1) :=
    (measurable_pi_apply 1).comp measurable_snd
  have hA : MeasurableSet A :=
    (h₁.preimage (hzero.prodMk hone)).inter
      ((h₂.preimage (measurable_fst.prodMk hzero)).inter (hG.preimage measurable_fst))
  have he := measurePreserving_piFinSuccAbove (fun _ : Fin 3 => μ) 2
  change (Measure.pi fun _ : Fin 3 => μ) (e ⁻¹' A) ≤ _
  rw [he.measure_preimage_equiv A, Measure.prod_apply hA]
  calc
    _ ≤ ∫⁻ x, G.indicator (fun _ => a*b) x ∂μ := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ G
      · have hsection : Prod.mk x ⁻¹' A =
            {w : Fin 2 → Ω | w 0 ∈ Prod.mk x ⁻¹' E₂ ∧ (w 0,w 1) ∈ E₁} := by
          ext w
          simp [A, hx, and_comm]
        change (Measure.pi fun _ : Fin 2 => μ) (Prod.mk x ⁻¹' A) ≤ _
        rw [indicator_of_mem hx, hsection]
        have hs := arr_visit_fin_two μ (fun y z => (y,z) ∈ E₁) a (Prod.mk x ⁻¹' E₂)
          (h₂.preimage (measurable_const.prodMk measurable_id))
          (h₁.preimage ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))) ha
        exact hs.trans (mul_le_mul' le_rfl (hb x))
      · simp [A, hx]
    _ = a * b * μ G := by rw [lintegral_indicator hG, lintegral_const, Measure.restrict_apply_univ]

end ChaosF.Proofs
