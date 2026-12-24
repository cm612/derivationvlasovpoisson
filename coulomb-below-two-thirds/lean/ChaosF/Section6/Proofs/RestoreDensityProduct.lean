module
public import ChaosF.Section6.Proofs.RestoreConditionalDensity

@[expose] public section
namespace ChaosF.S6
open Set MeasureTheory ChaosF.Proofs
open scoped ENNReal NNReal

/-- The image under an anti-Lipschitz spatial map of the free
conditional offsets has a product-test bound with no independence
assumption on the image coordinates. -/
theorem restore_conditional_density_product {ι : Type*} [Fintype ι]
    (g : ι → Pos → ℝ≥0∞) (hg : ∀ i, Measurable (g i))
    (hp : ∀ i, IsProbabilityMeasure (volume.withDensity (g i)))
    (B : ℝ≥0∞) (hB : ∀ i x, g i x ≤ B)
    (hu : ∀ i x, 1 < ‖x‖ → g i x = 0)
    (f : (ι × Fin 3 → ℝ) → (ι × Fin 3 → ℝ)) (hf : Measurable f)
    (L : ℝ≥0)
    (hanti : ∀ X, (∀ i, ‖probeUnflat X i‖ ≤ 1) → ∀ Y, (∀ i, ‖probeUnflat Y i‖ ≤ 1) →
      dist X Y ≤ (L:ℝ) * dist (f X) (f Y))
    (G : ι → Pos → ℝ≥0∞) (hG : ∀ i, Measurable (G i)) :
    (∫⁻ x : ι → Pos, ∏ i, G i (probeUnflat (f (probeFlat x)) i)
      ∂(Measure.pi fun i => volume.withDensity (g i))) ≤
      ∏ i, B * (L:ℝ≥0∞)^3 * ∫⁻ y, G i y := by
  classical
  let Z (X : ι × Fin 3 → ℝ) := ∏ i, G i (probeUnflat X i)
  have hU (i : ι) : Measurable (fun X : ι × Fin 3 → ℝ => probeUnflat X i) :=
    (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun k => measurable_pi_apply (i,k))
  have hZ : Measurable Z :=
    Finset.measurable_prod _ fun i _ => (hG i).comp (hU i)
  refine (restore_conditional_density g hg hp B hB hu f hf L hanti Z hZ).trans_eq ?_
  have he : (∫⁻ X, Z X) = ∏ i, ∫⁻ y, G i y := by
    rw [←probe_flat_volume.lintegral_comp hZ]
    simp only [Z,probe_unflat_flat]
    exact probe_lint_pi volume G hG
  rw [he,Fintype.card_prod,Fintype.card_fin,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,mul_pow,←pow_mul,Nat.mul_comm 3,mul_assoc]

end ChaosF.S6
