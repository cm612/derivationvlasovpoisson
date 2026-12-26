module
public import RieszChaos.ProofsB.Mid.MidRawCertificate
public import RieszChaos.ProofsB.Mid.MidUniformRawL2
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
/-- Convert a finite absolute extended integral into the desired
real first norm, without silently using integral totalization. -/
theorem mid_integrable_L1_of_bound {X : Type} [MeasurableSpace X] {μ : Measure X}
    (F : X→ℝ) (hF : AEStronglyMeasurable F μ) {C : ℝ} (hC : 0 ≤ C)
    (H : (∫⁻ x,ENNReal.ofReal |F x| ∂μ) ≤ ENNReal.ofReal C) :
    Integrable F μ ∧ (∫ x,|F x| ∂μ) ≤ C := by
  have hi : Integrable F μ := by
    refine ⟨hF,?_⟩
    unfold HasFiniteIntegral
    simp only [←ofReal_norm,Real.norm_eq_abs]
    exact H.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hi,?_⟩
  rw [←ENNReal.ofReal_le_ofReal_iff hC,ofReal_integral_eq_lintegral_ofReal hi.abs (ae_of_all _ fun _=>abs_nonneg _)]
  exact H

/-- Cauchy-Schwarz on a probability law, in precisely the raw norm
notation used by the certificate. -/
theorem mid_real_L1_le_L2 {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (F : X→ℝ) (hF : AEStronglyMeasurable F μ) (hF2 : Integrable (fun x=>F x^2) μ) :
    Integrable F μ ∧ (∫ x,|F x| ∂μ) ≤ Real.sqrt (∫ x,F x^2 ∂μ) := by
  have hp := (memLp_two_iff_integrable_sq hF).mpr hF2
  have hi := MemLp.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2) hp
  have hp1 : eLpNorm F 1 μ ≤ eLpNorm F 2 μ := eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1:ℝ≥0∞)≤2)
  refine ⟨hi,?_⟩
  rw [mid_real_L2_eq F hF hF2]
  have h1 : (∫ x,|F x| ∂μ)=(eLpNorm F 1 μ).toReal := by
    rw [eLpNorm_one_eq_lintegral_enorm,integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _=>abs_nonneg _) hi.abs.aestronglyMeasurable]
    simp only [←ofReal_norm,Real.norm_eq_abs]
    exact hF
  rw [h1]
  exact ENNReal.toReal_mono hp.eLpNorm_lt_top.ne hp1

/-- Absolute first norm of a sum of five integrable components, on
the actual law. The premise is an almost-everywhere identity. -/
theorem mid_L1_five {X : Type} [MeasurableSpace X] {μ : Measure X}
    (F A B C D E : X→ℝ) (hA : Integrable A μ) (hB : Integrable B μ)
    (hC : Integrable C μ) (hD : Integrable D μ) (hE : Integrable E μ)
    (he : ∀ᵐ x ∂μ,F x=A x+B x+C x+D x+E x) :
    Integrable F μ ∧ (∫ x,|F x| ∂μ) ≤
      (∫ x,|A x| ∂μ)+(∫ x,|B x| ∂μ)+(∫ x,|C x| ∂μ)+(∫ x,|D x| ∂μ)+(∫ x,|E x| ∂μ) := by
  have hsum : Integrable (fun x=>A x+B x+C x+D x+E x) μ := (((hA.add hB).add hC).add hD).add hE
  have hF := hsum.congr (he.mono fun x hx=>hx.symm)
  refine ⟨hF,?_⟩
  rw [integral_congr_ae (he.mono fun x hx=>congrArg abs hx)]
  have hd : Integrable (fun x=>|A x|+|B x|+|C x|+|D x|+|E x|) μ := (((hA.abs.add hB.abs).add hC.abs).add hD.abs).add hE.abs
  have hbound (x : X) : |A x+B x+C x+D x+E x|≤|A x|+|B x|+|C x|+|D x|+|E x| := by
    have h1 := abs_add_le (A x) (B x)
    have h2 := (abs_add_le (A x+B x) (C x)).trans (add_le_add h1 le_rfl)
    have h3 := (abs_add_le (A x+B x+C x) (D x)).trans (add_le_add h2 le_rfl)
    exact (abs_add_le (A x+B x+C x+D x) (E x)).trans (add_le_add h3 le_rfl)
  refine (integral_mono hsum.abs hd hbound).trans_eq ?_
  have hAB : Integrable (fun x=>|A x|+|B x|) μ := hA.abs.add hB.abs
  have hABC : Integrable (fun x=>|A x|+|B x|+|C x|) μ := hAB.add hC.abs
  have hABCD : Integrable (fun x=>|A x|+|B x|+|C x|+|D x|) μ := hABC.add hD.abs
  rw [integral_add hABCD hE.abs,integral_add hABC hD.abs,integral_add hAB hC.abs,integral_add hA.abs hB.abs]
end RieszChaos.ProofsB
