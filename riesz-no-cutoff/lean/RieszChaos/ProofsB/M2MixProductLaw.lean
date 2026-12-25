module

public import RieszChaos.ProofsB.M2MixBase
public import RieszChaos.ProofsB.M2ProductOsc

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProduct InnerProductSpace BigOperators ENNReal

namespace RieszChaos.ProofsB.Mixture

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

/-- The one-particle mixture density measure is the convex combination of the
Gaussian one-particle measure and the `W` measure. -/
lemma oneParticleMeasure_mixDensity_eq {f : ℝ → Phase → ℝ} {W : Phase → ℝ} {M : ℝ}
    (hW : IsReferenceMixtureDensity W M) {N : ℕ} {s : ℝ}
    (hfmeas : Measurable (f s)) (hfnn : ∀ z : Phase, 0 ≤ f s z) :
    oneParticleMeasure (mixDensity f W N s) =
      ENNReal.ofReal (1 - (N : ℝ)⁻¹) • oneParticleMeasure (f s) +
        ENNReal.ofReal ((N : ℝ)⁻¹) • oneParticleMeasure W := by
  have ha0 : 0 ≤ 1 - (N : ℝ)⁻¹ := one_sub_inv_natCast_nonneg N
  have hb0 : 0 ≤ (N : ℝ)⁻¹ := inv_natCast_nonneg N
  let A : Phase → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (1 - (N : ℝ)⁻¹) * ENNReal.ofReal (f s z)
  let B : Phase → ℝ≥0∞ := fun z =>
    ENNReal.ofReal ((N : ℝ)⁻¹) * ENNReal.ofReal (W z)
  have hAmeas : Measurable A :=
    measurable_const.mul (ENNReal.measurable_ofReal.comp hfmeas)
  have hBmeas : Measurable B :=
    measurable_const.mul (ENNReal.measurable_ofReal.comp hW.continuous.measurable)
  have hfun : (fun z : Phase => ENNReal.ofReal (mixDensity f W N s z)) = A + B := by
    funext z
    rw [mixDensity_apply]
    change ENNReal.ofReal _ =
      ENNReal.ofReal (1 - (N : ℝ)⁻¹) * ENNReal.ofReal (f s z) +
        ENNReal.ofReal ((N : ℝ)⁻¹) * ENNReal.ofReal (W z)
    rw [ENNReal.ofReal_add (mul_nonneg ha0 (hfnn z)) (mul_nonneg hb0 (hW.nonneg z)),
      ENNReal.ofReal_mul ha0, ENNReal.ofReal_mul hb0]
  have hAeq : A = ENNReal.ofReal (1 - (N : ℝ)⁻¹) •
      (fun z : Phase => ENNReal.ofReal (f s z)) := by
    funext z
    simp [A, Pi.smul_apply, smul_eq_mul]
  have hBeq : B = ENNReal.ofReal ((N : ℝ)⁻¹) •
      (fun z : Phase => ENNReal.ofReal (W z)) := by
    funext z
    simp [B, Pi.smul_apply, smul_eq_mul]
  have hfirst : (volume : Measure Phase).withDensity A =
      ENNReal.ofReal (1 - (N : ℝ)⁻¹) • oneParticleMeasure (f s) := by
    rw [hAeq]
    exact withDensity_smul (μ := (volume : Measure Phase)) _ (ENNReal.measurable_ofReal.comp hfmeas)
  have hsecond : (volume : Measure Phase).withDensity B =
      ENNReal.ofReal ((N : ℝ)⁻¹) • oneParticleMeasure W := by
    rw [hBeq]
    exact withDensity_smul (μ := (volume : Measure Phase)) _
      (ENNReal.measurable_ofReal.comp hW.continuous.measurable)
  unfold oneParticleMeasure
  rw [hfun, withDensity_add_left hAmeas B, hfirst, hsecond]
  rfl

end RieszChaos.ProofsB.Mixture
