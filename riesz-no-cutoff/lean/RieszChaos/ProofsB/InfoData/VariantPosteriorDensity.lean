module
public import RieszChaos.Proofs.GoodPoints
public import RieszChaos.ProofsB.InfoData.PerturbFixedQParam

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set RieszChaos.Proofs

/-- The posterior Fisher-entry integrability follows from the genuine
positive normalized densities, joint measurability, and the exact
parameter derivative bounds. -/
theorem w1_variant_fisher_entry_integrable {ell m : ℕ} {a Cstar : ℝ}
    (ha : 0<a) (hCs : 0<Cstar) (g : ParameterSpace ell→Phase→ℝ)
    (hp : ∀ η∈doubledParameterBox a ell,IsPositiveProbabilityDensity (g η))
    (hm : JointMeasurableOnDoubledBox g a)
    (hd : paramLogDerivativeBound g a m Cstar) :
    fisherEntryIntegrable g a := by
  intro η hη i j
  obtain ⟨hS,_⟩ := score_hessian_means g a Cstar m ha hCs hp hm hd η hη
  have hbound (z : Phase) : ‖fisherScore g a η z i*fisherScore g a η z j‖≤(Cstar*(m:ℝ)^9)^2 := by
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,sq]
    exact mul_le_mul (score_bound_on_box g a Cstar m ha hd η hη i z)
      (score_bound_on_box g a Cstar m ha hd η hη j z) (abs_nonneg _) (by positivity)
  have H := (hp η hη).integrable.bdd_smul ((Cstar*(m:ℝ)^9)^2)
    ((hS i).1.mul (hS j).1).aestronglyMeasurable (ae_of_all _ hbound)
  change Integrable (fun z=>fisherScore g a η z i * fisherScore g a η z j *g η z) volume at H
  exact H

theorem w1_variant_posterior_density {ell m N : ℕ} {a Cstar t : ℝ}
    (ha : 0<a) (hCs : 0<Cstar) (D : ParameterizedLaw ell)
    (h0 : ∀ η∈doubledParameterBox a ell,IsPositiveProbabilityDensity (D.f0 η))
    (ht : ∀ η∈doubledParameterBox a ell,IsPositiveProbabilityDensity (D.qt N t η))
    (hm0 : JointMeasurableOnDoubledBox D.f0 a) (hmt : JointMeasurableOnDoubledBox (D.qt N t) a)
    (hd : PosteriorDerivativeBounds D a N t m Cstar) :
    PosteriorDensityAssumptions D a N t :=
  ⟨h0,ht,hm0,hmt,w1_variant_fisher_entry_integrable ha hCs D.f0 h0 hm0 hd.1,
    w1_variant_fisher_entry_integrable ha hCs (D.qt N t) ht hmt hd.2⟩

end RieszChaos.ProofsB
