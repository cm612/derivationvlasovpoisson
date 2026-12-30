module

public import RieszChaos.ProofsB.VarSup.MixtureJets
public import RieszChaos.Proofs.GoodPoints

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set Proofs

set_option maxHeartbeats 150000 in
/-- Restricting the log jets to coordinate directions gives the posterior
parameter derivative bounds. -/
theorem varSup_param_bound_of_jets {ell m : ℕ} {a K : ℝ}
    (hK : 1 ≤ K) (g : ParameterSpace ell → Phase → ℝ)
    (hJ : VarSupLogJets g a (K * (m : ℝ)^9)) :
    paramLogDerivativeBound g a m (K^3) := by
  refine ⟨fun z => (hJ z).1, ?_⟩
  intro j hj hj3 indices η hη z
  unfold paramPartialDeriv
  rw [← Real.norm_eq_abs]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  have hpow : K^j ≤ K^3 := pow_le_pow_right₀ hK hj3
  have hbound : (K * (m : ℝ)^9)^j ≤ K^3 * (m : ℝ)^(9*j) := by
    rw [mul_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_right hpow (by positivity)
  simpa using ((hJ z).2 j hj hj3 η hη).trans hbound

set_option maxHeartbeats 150000 in
/-- The Fisher integrands are integrable whenever the scores are measurable
and bounded by the parameter derivative estimates. -/
theorem varSup_fisher_entry_integrable {ell m : ℕ} {a Cstar : ℝ}
    (ha : 0 < a) (hCs : 0 < Cstar) (g : ParameterSpace ell → Phase → ℝ)
    (hp : ∀ η ∈ doubledParameterBox a ell, IsPositiveProbabilityDensity (g η))
    (hm : JointMeasurableOnDoubledBox g a)
    (hd : paramLogDerivativeBound g a m Cstar) :
    fisherEntryIntegrable g a := by
  intro η hη i j
  obtain ⟨hS, _⟩ := score_hessian_means g a Cstar m ha hCs hp hm hd η hη
  have hbound (z : Phase) :
      ‖fisherScore g a η z i * fisherScore g a η z j‖ ≤ (Cstar * (m : ℝ)^9)^2 := by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, sq]
    exact mul_le_mul (score_bound_on_box g a Cstar m ha hd η hη i z)
      (score_bound_on_box g a Cstar m ha hd η hη j z) (abs_nonneg _) (by positivity)
  exact (hp η hη).integrable.bdd_mul
    ((hS i).1.mul (hS j).1).aestronglyMeasurable (Filter.Eventually.of_forall hbound)

set_option maxHeartbeats 200000 in
/-- The mixture of a parameter-dependent probability density with a fixed
reference density satisfies the posterior derivative and density assumptions. -/
theorem varSup_mix_posterior {ell m N : ℕ} {a D : ℝ} (ha : 0 < a) (hD : 1 ≤ D)
    (P : ParameterizedLaw ell) (t : ℝ) (g : ParameterSpace ell → Phase → ℝ)
    (W : Phase → ℝ) (hW : IsPositiveProbabilityDensity W) (hmW : Measurable W)
    (δ : ℝ) (hδ : δ ∈ Icc 0 1)
    (he : P.qt N t = fun η z => (1 - δ) * g η z + δ * W z)
    (h0 : ∀ η ∈ doubledParameterBox a ell, IsPositiveProbabilityDensity (P.f0 η))
    (hp : ∀ η ∈ doubledParameterBox a ell, IsPositiveProbabilityDensity (g η))
    (hm0 : JointMeasurableOnDoubledBox P.f0 a) (hm : JointMeasurableOnDoubledBox g a)
    (hj0 : VarSupLogJets P.f0 a (D * (m : ℝ)^9))
    (hj : VarSupLogJets g a (D * (m : ℝ)^9)) :
    PosteriorDerivativeBounds P a N t m ((6*D)^3) ∧ PosteriorDensityAssumptions P a N t ∧
      paramLogDerivativeBound g a m ((6*D)^3) ∧ fisherEntryIntegrable g a := by
  have hK : (1 : ℝ) ≤ 6*D := by linarith
  have hDC : D^3 ≤ (6*D)^3 := by
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have hCs : 0 < (6*D)^3 := pow_pos (by linarith) _
  have htranslate (q : ParameterSpace ell → Phase → ℝ)
      (hq : VarSupLogJets q a (D * (m : ℝ)^9)) : paramLogDerivativeBound q a m ((6*D)^3) := by
    obtain ⟨hcont, hbound⟩ := varSup_param_bound_of_jets hD q hq
    refine ⟨hcont, fun j hj hj3 indices η hη z => (hbound j hj hj3 indices η hη z).trans ?_⟩
    exact mul_le_mul_of_nonneg_right hDC (by positivity)
  have hd0 := htranslate P.f0 hj0
  have hdg := htranslate g hj
  have hdq : paramLogDerivativeBound (P.qt N t) a m ((6*D)^3) := by
    apply varSup_param_bound_of_jets hK
    rw [he, mul_assoc]
    exact varSup_mix_jet_bound ha (by positivity) g (fun η hη => (hp η hη).positive)
      hj δ hδ W hW.positive
  have hpq : ∀ η ∈ doubledParameterBox a ell, IsPositiveProbabilityDensity (P.qt N t η) := by
    intro η hη
    rw [he]
    have hg := hp η hη
    have hi := hg.integrable.const_mul (1 - δ)
    have hw := hW.integrable.const_mul δ
    refine ⟨fun z => ?_, hi.add hw, ?_⟩
    · rcases hδ.1.eq_or_lt with hzero | hpos
      · simp [← hzero, hg.positive z]
      · exact add_pos_of_nonneg_of_pos
          (mul_nonneg (sub_nonneg.mpr hδ.2) (hg.positive z).le) (mul_pos hpos (hW.positive z))
    · change (∫ z, (1 - δ) * g η z + δ * W z) = 1
      rw [integral_add hi hw, integral_const_mul, integral_const_mul,
        hg.integral_eq_one, hW.integral_eq_one]
      ring
  have hmq : JointMeasurableOnDoubledBox (P.qt N t) a := by
    rw [he]
    exact (measurable_const.mul hm).add (measurable_const.mul (hmW.comp measurable_snd))
  exact ⟨⟨hd0, hdq⟩,
    ⟨h0, hpq, hm0, hmq, varSup_fisher_entry_integrable ha hCs P.f0 h0 hm0 hd0,
      varSup_fisher_entry_integrable ha hCs (P.qt N t) hpq hmq hdq⟩,
    hdg, varSup_fisher_entry_integrable ha hCs g hp hm hdg⟩

end RieszChaos.ProofsB
