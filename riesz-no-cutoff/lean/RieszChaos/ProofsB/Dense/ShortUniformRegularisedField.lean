module

public import RieszChaos.ProofsB.InfoGram.ShortUniformGenerator
public import RieszChaos.ProofsB.ECM1UniformOpNorm

/-! # Uniform cutoff field caps from the same actual density bound -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory RieszChaos.Proofs
open scoped ENNReal

/-- The regularized diagonal estimate needs no derivative or decay
constant that varies with the active parameter or the lattice. -/
theorem dense_short_uniform_regularised_field {T t F : ℝ} {f : ℝ→Phase→ℝ}
    {Φ : ℝ→ℝ→Phase→Phase} (hf : SoftProfileCoulomb T f) (H : SoftVlasovFrameFields T f Φ)
    (hT : 0 < T) (ht : t∈softTimeInterval T) (hF : 0 ≤ F)
    (hρ : ∀ x,|spatialDensity f t x| ≤ F)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) {d : ℝ} (hd : 0 < d) (x : Pos) :
    ‖regularisedRieszField 2 χ d f t x‖ ≤ F*(4*Real.pi)+1 := by
  let ρ := spatialDensity f t
  let μ := vlasovMeasure f t
  letI : IsProbabilityMeasure μ := ecm1_isProbabilityMeasure_vlasovMeasure H
    (ecm1_isProbabilityMeasure_vlasovMeasure_zero hf hT) ht
  have hρ₀ (y : Pos) : 0 ≤ ρ y :=
    integral_nonneg fun v=>(SoftProfileCoulomb.positive_at hf ht (y,v)).le
  have hI : Integrable ρ := soft_spatialDensity_integrable hf ht
  have hm : Measurable ρ := (soft_spatialDensity_continuous hf ht).measurable
  have hMass : (∫ y,ρ y)=1 := by
    have V := infoGram_short_spatial_lintegral hf ht (fun _=>1) measurable_const
    change (∫⁻ _ : Phase,1 ∂μ)=∫⁻ y : Pos,(1:ℝ≥0∞)*ENNReal.ofReal (ρ y) at V
    rw [lintegral_const,measure_univ,mul_one] at V
    simp only [one_mul] at V
    rw [← ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall hρ₀)] at V
    exact ENNReal.ofReal_eq_one.mp V.symm
  obtain ⟨hInt,hPot⟩ := infoGram_bounded_spatial_potential ρ hm hρ₀ hI hMass hF
    (fun y=>(le_abs_self _).trans (hρ y)) x
  let V (y : Pos) := regularisedKernel 2 χ d (x-y)
  have hV : Measurable V := (pr_regKernel_measurable (α:=2) hχ hd).comp (measurable_const.sub measurable_id)
  have hVle (y : Pos) : ‖ρ y • V y‖ ≤ ρ y*‖x-y‖^(-(2:ℝ)) := by
    rw [norm_smul,Real.norm_of_nonneg (hρ₀ y)]
    apply mul_le_mul_of_nonneg_left ((ecm1_regKernel_le_riesz hχ d (x-y)).trans ?_) (hρ₀ y)
    by_cases h : x-y=0
    · simp [h,rieszKernel_zero]
    · rw [tb_K_norm h,Real.rpow_neg (norm_nonneg _),Real.rpow_two]
  have hvI : Integrable (fun y=>ρ y • V y) :=
    hInt.mono' (hm.smul hV).aestronglyMeasurable (Filter.Eventually.of_forall hVle)
  change ‖∫ y,ρ y • V y‖ ≤ _
  exact (norm_integral_le_integral_norm _).trans ((integral_mono hvI.norm hInt hVle).trans hPot)

end RieszChaos.ProofsB
