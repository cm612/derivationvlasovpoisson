module

public import RieszChaos.ProofsB.InfoData.PerturbFixedQParam
public import RieszChaos.ProofsB.InfoGram.ActiveFisherIntegrable

/-! # Actual posterior density assumptions from canonical chart regularity -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory

theorem variant_fixed_block_regularity {ell m N : ℕ} {a D C₀ t : ℝ}
    (ha : 0<a) (hD : 1≤D) (hC₀ : 0≤C₀) (hN : 2≤N)
    (f₀ : ParameterSpace ell→Phase→ℝ) (f : ParameterSpace ell→ℝ→Phase→ℝ)
    (hInit : paramLogDerivativeBound f₀ a m C₀)
    (hJets : W1ParameterLogJets (fun η=>f η t) a (D*(m:ℝ)^9))
    (hI₀ : ∀ η∈doubledParameterBox a ell,IsPositiveProbabilityDensity (f₀ η))
    (hIt : ∀ η∈doubledParameterBox a ell,IsPositiveProbabilityDensity (f η t))
    (hM₀ : JointMeasurableOnDoubledBox f₀ a)
    (hMt : JointMeasurableOnDoubledBox (fun η=>f η t) a)
    (choice : FixedQChoice) :
    let P : ParameterizedLaw ell := ⟨f₀,fun N t η=>fixedQ choice (f η) N t⟩
    PosteriorDerivativeBounds P a N t m (C₀+6*D^3) ∧
    PosteriorDensityAssumptions P a N t := by
  intro P
  have hDer := w1_perturb_posterior_from_jets ha hC₀ hD t (fun η hη=>(hIt η hη).positive)
    hInit hJets choice N (by omega)
  have hMP : JointMeasurableOnDoubledBox (P.qt N t) a := by
    cases choice
    · exact hMt
    · exact (hMt.const_mul _).add ((fixedW_measurable.comp measurable_snd).const_mul _)
  have hIP (η : ParameterSpace ell) (hη : η∈doubledParameterBox a ell) :
      IsPositiveProbabilityDensity (P.qt N t η) := by
    have H := hIt η hη
    cases choice
    · exact H
    · have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
      have hn₀ : (0:ℝ) < N := by linarith
      have hc : 0<1-(N:ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
      change IsPositiveProbabilityDensity (fun z=>(1-(N:ℝ)⁻¹)*f η t z+(N:ℝ)⁻¹*fixedW z)
      refine ⟨fun z=>add_pos_of_pos_of_nonneg (mul_pos hc (H.positive z))
        (mul_nonneg (inv_nonneg.mpr hn₀.le) (fixedW_pos z).le),
        (H.integrable.const_mul _).add (fixedW_integrable.const_mul _),?_⟩
      rw [integral_add (H.integrable.const_mul _) (fixedW_integrable.const_mul _),
        integral_const_mul,integral_const_mul,H.integral_eq_one,fixedW_integral_one]
      ring
  exact ⟨hDer,hI₀,hIP,hM₀,hMP,
    infoGram_active_fisher_integrable ha _ hM₀ hDer.1 hI₀,
    infoGram_active_fisher_integrable ha _ hMP hDer.2 hIP⟩

end RieszChaos.ProofsB
