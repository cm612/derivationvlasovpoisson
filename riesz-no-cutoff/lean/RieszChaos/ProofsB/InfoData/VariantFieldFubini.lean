module
public import RieszChaos.ProofsB.InfoData.VariantJointFieldJets
public import RieszChaos.Proofs.Centring

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set

/-- Integrability of `z' ↦ f_t(z') K(x - x')` on phase space, from the integrability of the
Riesz convolution `field_integrable` (Tonelli on the velocity variable). -/
theorem w1_variant_phase_kernel_integrable {α ρ T : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (hχ : VariantTailCutoff χ) (hα : 1<α) (hρ : 0≤ρ) (h : IsVariantClassicalVlasovOn α ρ χ T f)
    {t : ℝ} (ht : t ∈ fixedTimeInterval T) (hp : ∀ z,0≤f t z) (hm : Measurable (f t)) (x : Pos) :
    Integrable (fun z : Phase => f t z • variantKernel α ρ χ (x - z.1)) (volume : Measure Phase) := by
  have hF : Measurable (fun z : Phase => f t z • variantKernel α ρ χ (x - z.1)) :=
    hm.smul
      ((w1_variant_kernel_measurable α ρ χ hχ hα hρ).comp (measurable_const.sub measurable_fst))
  rw [Measure.volume_eq_prod, integrable_prod_iff hF.aestronglyMeasurable]
  constructor
  · exact Filter.Eventually.of_forall fun y =>
      (h.spatialDensity_integrable t ht y).smul_const (variantKernel α ρ χ (x - y))
  · have hfield := (h.field_integrable t ht x).norm
    refine hfield.congr (Filter.Eventually.of_forall fun y => ?_)
    have hρ' : 0≤spatialDensity f t y := integral_nonneg fun v=>hp (y,v)
    calc ‖spatialDensity f t y • variantKernel α ρ χ (x - y)‖
        = spatialDensity f t y * ‖variantKernel α ρ χ (x - y)‖ := by
          rw [norm_smul, Real.norm_of_nonneg hρ']
      _ = ∫ v : Pos, ‖f t (y, v) • variantKernel α ρ χ (x - y)‖ := by
          rw [spatialDensity, ← integral_mul_const]
          congr 1
          funext v
          rw [norm_smul, Real.norm_of_nonneg (hp (y,v))]

/-- Fubini identity: `∫ f_t(z') K(x - x'_1) dz' = E_t(x)` (TeX 90, 176–180). -/
theorem w1_variant_phase_field_fubini {α ρ T : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (hχ : VariantTailCutoff χ) (hα : 1<α) (hρ : 0≤ρ) (h : IsVariantClassicalVlasovOn α ρ χ T f)
    {t : ℝ} (ht : t ∈ fixedTimeInterval T) (hp : ∀ z,0≤f t z) (hm : Measurable (f t)) (x : Pos) :
    ∫ z : Phase, f t z • variantKernel α ρ χ (x - z.1) = variantRieszField α ρ χ f t x := by
  have hint := w1_variant_phase_kernel_integrable hχ hα hρ h ht hp hm x
  rw [Measure.volume_eq_prod, integral_prod _ (by rw [← Measure.volume_eq_prod]; exact hint)]
  unfold variantRieszField
  congr 1
  funext y
  show ∫ v : Pos, f t (y, v) • variantKernel α ρ χ (x - y) = spatialDensity f t y • variantKernel α ρ χ (x - y)
  rw [spatialDensity, integral_smul_const]


end RieszChaos.ProofsB
