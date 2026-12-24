module

public import RieszChaos.Infra.Schatten
public import RieszChaos.Proofs.KernelAdjoint

/-!
# Joint time-space integrability from uniform Schur bounds

If `K s` are Schur kernels with uniform row/column `L¹` bounds on a time
interval `[a,b]`, and `(s,z,z') ↦ K s z z'` is jointly measurable, then
`K s z z' * f z' * g z` is integrable on `(time interval) × (μ × μ)` for
`f, g ∈ L²(μ)`. This discharges the Fubini/joint-integrability hypothesis in
`TimeIntegralKernel.lean` from the uniform Schur bounds available for the
pulled-back linearised kernel.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB

open RieszChaos
open RieszChaos.Proofs

/-- Joint time–space integrability of `K(s,z,z') f(z') g(z)` from uniform
Schur bounds and joint measurability. -/
theorem integrable_time_schur_mul {μ : Measure Phase} [SFinite μ]
    {K : ℝ → Phase → Phase → ℝ} {a b : ℝ} (hab : a ≤ b)
    {Cr Cc : NNReal}
    (hKm : AEStronglyMeasurable
      (fun q : ℝ × (Phase × Phase) => K q.1 q.2.1 q.2.2)
      ((volume.restrict (Set.uIoc a b)).prod (μ.prod μ)))
    (hKm_s : ∀ s ∈ Set.Icc a b, Measurable (Function.uncurry (K s)))
    (hrow : ∀ s ∈ Set.Icc a b, ∀ᵐ z ∂μ,
      ∫⁻ z', ‖K s z z'‖ₑ ∂μ ≤ (Cr : ℝ≥0∞))
    (hcol : ∀ s ∈ Set.Icc a b, ∀ᵐ z' ∂μ,
      ∫⁻ z, ‖K s z z'‖ₑ ∂μ ≤ (Cc : ℝ≥0∞))
    (f g : Lp ℝ 2 μ) :
    Integrable (fun q : ℝ × (Phase × Phase) =>
      K q.1 q.2.1 q.2.2 * (f : Phase → ℝ) q.2.2 * (g : Phase → ℝ) q.2.1)
      ((volume.restrict (Set.uIoc a b)).prod (μ.prod μ)) := by
  have ihsub : Set.uIoc a b ⊆ Set.Icc a b := by
    intro s hs
    rw [Set.uIoc_of_le hab] at hs
    exact Set.Ioc_subset_Icc_self hs
  have hf2_meas : AEMeasurable (fun q : ℝ × (Phase × Phase) =>
      ENNReal.ofReal ((f : Phase → ℝ) q.2.2 ^ 2)) ((volume.restrict (Set.uIoc a b)).prod (μ.prod μ)) := by
    have hf : AEStronglyMeasurable (fun q : ℝ × (Phase × Phase) =>
        (f : Phase → ℝ) q.2.2) ((volume.restrict (Set.uIoc a b)).prod (μ.prod μ)) :=
      (Lp.aestronglyMeasurable f).comp_snd.comp_snd
    exact (hf.aemeasurable.pow_const 2).ennreal_ofReal
  have hg2_meas : AEMeasurable (fun q : ℝ × (Phase × Phase) =>
      ENNReal.ofReal ((g : Phase → ℝ) q.2.1 ^ 2)) ((volume.restrict (Set.uIoc a b)).prod (μ.prod μ)) := by
    have hg : AEStronglyMeasurable (fun q : ℝ × (Phase × Phase) =>
        (g : Phase → ℝ) q.2.1) ((volume.restrict (Set.uIoc a b)).prod (μ.prod μ)) :=
      ((Lp.aestronglyMeasurable g).comp_fst).comp_snd
    exact (hg.aemeasurable.pow_const 2).ennreal_ofReal
  have hfin_f : ∫⁻ y, ENNReal.ofReal ((f : Phase → ℝ) y ^ 2) ∂μ < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal (Lp.memLp f).integrable_sq
      (ae_of_all _ fun y => sq_nonneg _)]
    exact ENNReal.ofReal_lt_top
  have hfin_g : ∫⁻ x, ENNReal.ofReal ((g : Phase → ℝ) x ^ 2) ∂μ < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal (Lp.memLp g).integrable_sq
      (ae_of_all _ fun x => sq_nonneg _)]
    exact ENNReal.ofReal_lt_top
  have hKa : AEStronglyMeasurable
      (fun q : ℝ × (Phase × Phase) => |K q.1 q.2.1 q.2.2|) ((volume.restrict (Set.uIoc a b)).prod (μ.prod μ)) := by
    simpa only [Real.norm_eq_abs] using hKm.norm
  -- Majorant 1: `|K(s,z,z')| f(z')²`
  have hG1 : Integrable (fun q : ℝ × (Phase × Phase) =>
      |K q.1 q.2.1 q.2.2| * (f : Phase → ℝ) q.2.2 ^ 2) ((volume.restrict (Set.uIoc a b)).prod (μ.prod μ)) := by
    refine ⟨hKa.mul ((Lp.aestronglyMeasurable f).comp_snd.comp_snd.pow 2), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun q =>
      mul_nonneg (abs_nonneg _) (sq_nonneg _))]
    have e : ∀ q : ℝ × (Phase × Phase),
        ENNReal.ofReal (|K q.1 q.2.1 q.2.2| * (f : Phase → ℝ) q.2.2 ^ 2) =
        ‖K q.1 q.2.1 q.2.2‖ₑ * ENNReal.ofReal ((f : Phase → ℝ) q.2.2 ^ 2) := by
      intro q
      rw [ENNReal.ofReal_mul (abs_nonneg _), Real.eNorm_eq_ofReal_abs]
    simp only [e]
    have hprod_meas : AEMeasurable
        (fun q : ℝ × (Phase × Phase) =>
          ‖K q.1 q.2.1 q.2.2‖ₑ * ENNReal.ofReal ((f : Phase → ℝ) q.2.2 ^ 2))
        ((volume.restrict (Set.uIoc a b)).prod (μ.prod μ)) := hKm.eNorm.mul hf2_meas
    rw [lintegral_prod
      (fun q : ℝ × (Phase × Phase) =>
        ‖K q.1 q.2.1 q.2.2‖ₑ * ENNReal.ofReal ((f : Phase → ℝ) q.2.2 ^ 2))
      hprod_meas]
    have hinner : ∀ s ∈ Set.Icc a b,
        ∫⁻ p : Phase × Phase,
          ‖K s p.1 p.2‖ₑ * ENNReal.ofReal ((f : Phase → ℝ) p.2 ^ 2) ∂(μ.prod μ) ≤
        (Cc : ℝ≥0∞) * ∫⁻ y, ENNReal.ofReal ((f : Phase → ℝ) y ^ 2) ∂μ := by
      intro s hs
      exact op_schur_col (hKm_s s hs) Cc (hcol s hs) _
        ((Lp.aestronglyMeasurable f).aemeasurable.pow_const 2).ennreal_ofReal
    calc ∫⁻ s, (∫⁻ p : Phase × Phase,
          ‖K s p.1 p.2‖ₑ * ENNReal.ofReal ((f : Phase → ℝ) p.2 ^ 2) ∂(μ.prod μ)) ∂(volume.restrict (Set.uIoc a b))
        ≤ ∫⁻ s, ((Cc : ℝ≥0∞) *
            ∫⁻ y, ENNReal.ofReal ((f : Phase → ℝ) y ^ 2) ∂μ) ∂(volume.restrict (Set.uIoc a b)) := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
          exact hinner s (ihsub hs)
      _ = volume (Set.uIoc a b) * ((Cc : ℝ≥0∞) *
            ∫⁻ y, ENNReal.ofReal ((f : Phase → ℝ) y ^ 2) ∂μ) := by
          rw [lintegral_const, Measure.restrict_apply_univ]
          exact mul_comm _ _
      _ < ⊤ := by
          rw [Real.volume_uIoc]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (ENNReal.mul_lt_top ENNReal.coe_lt_top hfin_f)
  -- Majorant 2: `|K(s,z,z')| g(z)²`
  have hG2 : Integrable (fun q : ℝ × (Phase × Phase) =>
      |K q.1 q.2.1 q.2.2| * (g : Phase → ℝ) q.2.1 ^ 2) ((volume.restrict (Set.uIoc a b)).prod (μ.prod μ)) := by
    refine ⟨hKa.mul (((Lp.aestronglyMeasurable g).comp_fst).comp_snd.pow 2), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun q =>
      mul_nonneg (abs_nonneg _) (sq_nonneg _))]
    have e : ∀ q : ℝ × (Phase × Phase),
        ENNReal.ofReal (|K q.1 q.2.1 q.2.2| * (g : Phase → ℝ) q.2.1 ^ 2) =
        ‖K q.1 q.2.1 q.2.2‖ₑ * ENNReal.ofReal ((g : Phase → ℝ) q.2.1 ^ 2) := by
      intro q
      rw [ENNReal.ofReal_mul (abs_nonneg _), Real.eNorm_eq_ofReal_abs]
    simp only [e]
    have hprod_meas : AEMeasurable
        (fun q : ℝ × (Phase × Phase) =>
          ‖K q.1 q.2.1 q.2.2‖ₑ * ENNReal.ofReal ((g : Phase → ℝ) q.2.1 ^ 2))
        ((volume.restrict (Set.uIoc a b)).prod (μ.prod μ)) := hKm.eNorm.mul hg2_meas
    rw [lintegral_prod
      (fun q : ℝ × (Phase × Phase) =>
        ‖K q.1 q.2.1 q.2.2‖ₑ * ENNReal.ofReal ((g : Phase → ℝ) q.2.1 ^ 2))
      hprod_meas]
    have hinner : ∀ s ∈ Set.Icc a b,
        ∫⁻ p : Phase × Phase,
          ‖K s p.1 p.2‖ₑ * ENNReal.ofReal ((g : Phase → ℝ) p.1 ^ 2) ∂(μ.prod μ) ≤
        (Cr : ℝ≥0∞) * ∫⁻ x, ENNReal.ofReal ((g : Phase → ℝ) x ^ 2) ∂μ := by
      intro s hs
      exact op_schur_row (hKm_s s hs) Cr (hrow s hs) _
        ((Lp.aestronglyMeasurable g).aemeasurable.pow_const 2).ennreal_ofReal
    calc ∫⁻ s, (∫⁻ p : Phase × Phase,
          ‖K s p.1 p.2‖ₑ * ENNReal.ofReal ((g : Phase → ℝ) p.1 ^ 2) ∂(μ.prod μ)) ∂(volume.restrict (Set.uIoc a b))
        ≤ ∫⁻ s, ((Cr : ℝ≥0∞) *
            ∫⁻ x, ENNReal.ofReal ((g : Phase → ℝ) x ^ 2) ∂μ) ∂(volume.restrict (Set.uIoc a b)) := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
          exact hinner s (ihsub hs)
      _ = volume (Set.uIoc a b) * ((Cr : ℝ≥0∞) *
            ∫⁻ x, ENNReal.ofReal ((g : Phase → ℝ) x ^ 2) ∂μ) := by
          rw [lintegral_const, Measure.restrict_apply_univ]
          exact mul_comm _ _
      _ < ⊤ := by
          rw [Real.volume_uIoc]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (ENNReal.mul_lt_top ENNReal.coe_lt_top hfin_g)
  -- Combine the majorants and dominate the product
  have hFm : AEStronglyMeasurable (fun q : ℝ × (Phase × Phase) =>
      K q.1 q.2.1 q.2.2 * (f : Phase → ℝ) q.2.2 * (g : Phase → ℝ) q.2.1)
      ((volume.restrict (Set.uIoc a b)).prod (μ.prod μ)) := by
    have h1 := hKm.mul ((Lp.aestronglyMeasurable f).comp_snd.comp_snd)
    have h2 := h1.mul (((Lp.aestronglyMeasurable g).comp_fst).comp_snd)
    refine h2.congr (ae_of_all _ fun q => ?_)
    simp [Pi.mul_apply]
  refine Integrable.mono' (hG1.add hG2) hFm (ae_of_all _ fun q => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have h1 : |(f : Phase → ℝ) q.2.2| * |(g : Phase → ℝ) q.2.1| ≤
      (f : Phase → ℝ) q.2.2 ^ 2 + (g : Phase → ℝ) q.2.1 ^ 2 := by
    nlinarith [sq_abs ((f : Phase → ℝ) q.2.2), sq_abs ((g : Phase → ℝ) q.2.1),
      sq_nonneg (|(f : Phase → ℝ) q.2.2| - |(g : Phase → ℝ) q.2.1|)]
  calc |K q.1 q.2.1 q.2.2| * |(f : Phase → ℝ) q.2.2| * |(g : Phase → ℝ) q.2.1|
      = |K q.1 q.2.1 q.2.2| * (|(f : Phase → ℝ) q.2.2| * |(g : Phase → ℝ) q.2.1|) := by ring
    _ ≤ |K q.1 q.2.1 q.2.2| *
          ((f : Phase → ℝ) q.2.2 ^ 2 + (g : Phase → ℝ) q.2.1 ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = (|K q.1 q.2.1 q.2.2| * (f : Phase → ℝ) q.2.2 ^ 2 +
          |K q.1 q.2.1 q.2.2| * (g : Phase → ℝ) q.2.1 ^ 2) := by ring

end RieszChaos.ProofsB
