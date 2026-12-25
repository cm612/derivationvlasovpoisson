module

public import ChaosF.Section7.Proofs.SignedIncrTimeAssembly

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory

/-- Integrable one-coordinate sections and their coarse-window absolute
bound supply the joint integrability used in both time assemblies. -/
theorem signed_incr_time_integrable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure ν] [SigmaFinite μ]
    (τ : Measure ℝ) [SigmaFinite τ] (G : (X×Y)×ℝ → ℝ) (hG : Measurable G)
    (S : Set ℝ) (hS : MeasurableSet S) (hSf : τ S ≠ ⊤) (C : ℝ) (hC : 0≤C)
    (hf : ∀ᵐ t ∂τ, ∀ᵐ y ∂ν,
      Integrable (fun x => G ((x,y),t)) μ ∧
      (∫ x, |G ((x,y),t)| ∂μ) ≤ S.indicator (fun _ => C) t) :
    Integrable G ((μ.prod ν).prod τ) := by
  let R := S.indicator (fun _ : ℝ => C)
  have hR : Integrable R τ := (integrable_indicator_iff hS).2 (integrableOn_const hSf)
  have hsection : ∀ᵐ t ∂τ,
      Integrable (fun xy => G (xy,t)) (μ.prod ν) ∧
        (∫ xy, ‖G (xy,t)‖ ∂(μ.prod ν)) ≤ R t := by
    filter_upwards [hf] with t ht
    have hgt : Measurable (fun xy => G (xy,t)) := hG.comp (measurable_id.prodMk measurable_const)
    have hRt : 0 ≤ R t := indicator_nonneg (fun _ _ => hC) t
    have hB : ∀ᵐ y ∂ν, (∫ x, ‖G ((x,y),t)‖ ∂μ) ≤ R t := by
      filter_upwards [ht] with y hy
      exact hy.2
    have hi : Integrable (fun xy => G (xy,t)) (μ.prod ν) := by
      apply (integrable_prod_iff' hgt.aestronglyMeasurable).2
      refine ⟨ht.mono (fun _ h => h.1),?_⟩
      refine (integrable_const (R t)).mono' hgt.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable ?_
      filter_upwards [hB] with y hy
      rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
      exact hy
    refine ⟨hi,?_⟩
    rw [integral_prod_symm _ hi.norm]
    exact (integral_mono_ae hi.norm.integral_prod_right (integrable_const (R t)) hB).trans_eq (by simp)
  apply (integrable_prod_iff' hG.aestronglyMeasurable).2
  refine ⟨hsection.mono (fun _ h => h.1),?_⟩
  refine hR.mono' hG.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable ?_
  filter_upwards [hsection] with t ht
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  exact ht.2

end ChaosF.S7
