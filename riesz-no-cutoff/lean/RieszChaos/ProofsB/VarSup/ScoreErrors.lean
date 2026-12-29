module

public import RieszChaos.ProofsB.VarSup.MixturePosterior
public import RieszChaos.ProofsB.VarSup.MixtureEntry

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set

set_option maxHeartbeats 100000 in
/-- A mixture of weight at most `1 / N` satisfies the posterior assumptions and changes
Fisher entries by at most a constant times `m ^ 18 / N`, uniformly on the doubled box. -/
theorem varSup_reference_error {ell m N : ℕ} {a D : ℝ} (ha : 0 < a) (hD : 1 ≤ D)
    (P : ParameterizedLaw ell) (t : ℝ) (g : ParameterSpace ell → Phase → ℝ)
    (W : Phase → ℝ) (hW : IsPositiveProbabilityDensity W) (hmW : Measurable W)
    (δ : ℝ) (hδ : δ ∈ Icc 0 1) (hN : 0 < N) (hδN : δ ≤ (N : ℝ)⁻¹)
    (he : P.qt N t = fun η z => (1 - δ) * g η z + δ * W z)
    (h0 : ∀ η ∈ doubledParameterBox a ell, IsPositiveProbabilityDensity (P.f0 η))
    (hp : ∀ η ∈ doubledParameterBox a ell, IsPositiveProbabilityDensity (g η))
    (hm0 : JointMeasurableOnDoubledBox P.f0 a) (hm : JointMeasurableOnDoubledBox g a)
    (hj0 : VarSupLogJets P.f0 a (D * (m : ℝ) ^ 9))
    (hj : VarSupLogJets g a (D * (m : ℝ) ^ 9)) :
    PosteriorDerivativeBounds P a N t m ((6 * D) ^ 3) ∧ PosteriorDensityAssumptions P a N t ∧
      ∀ η ∈ doubledParameterBox a ell, ∀ i j,
        |fisherTime P a N t η i j - fisherMatrix g a η i j| ≤
          (2 * ((6 * D) ^ 3) ^ 2) * (m : ℝ) ^ 18 / N := by
  obtain ⟨hderiv, hdens, hdg, hgi⟩ :=
    varSup_mix_posterior ha hD P t g W hW hmW δ hδ he h0 hp hm0 hm hj0 hj
  have hqi := hdens.2.2.2.2.2
  rw [he] at hqi
  refine ⟨hderiv, hdens, ?_⟩
  intro η hη i j
  let B := (6 * D) ^ 3 * (m : ℝ) ^ 9
  have hB : 0 ≤ B := by
    have hD₀ : 0 ≤ D := by linarith
    dsimp [B]
    positivity
  have hdiff (z : Phase) :
      DifferentiableWithinAt ℝ (fun ξ => g ξ z) (doubledParameterBox a ell) η := by
    have hexp : ContDiffOn ℝ 3 (fun ξ => Real.exp (Real.log (g ξ z)))
        (doubledParameterBox a ell) := Real.contDiff_exp.comp_contDiffOn (hdg.1 z)
    have hg : ContDiffOn ℝ 3 (fun ξ => g ξ z) (doubledParameterBox a ell) :=
      hexp.congr (fun ξ hξ => (Real.exp_log ((hp ξ hξ).positive z)).symm)
    exact hg.differentiableOn (by norm_num) η hη
  have hg := hp η hη
  have hentry := varSup_mixture_fisher_entry ha hδ.1 hδ.2 hB g W η hη
    hg.positive hW.positive hg.integrable hW.integrable hg.integral_eq_one hW.integral_eq_one
    hdiff (Proofs.score_bound_on_box g a ((6 * D) ^ 3) m ha hdg η hη) hgi hqi i j
  rw [fisherTime, he, abs_sub_comm]
  refine hentry.trans ?_
  have hN' : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hweight : δ * (N : ℝ) ≤ 1 := (le_div_iff₀ hN').mp (by simpa [one_div] using hδN)
  apply (le_div_iff₀ hN').mpr
  calc
    2 * δ * B ^ 2 * (N : ℝ) = (δ * (N : ℝ)) * (2 * B ^ 2) := by ring
    _ ≤ 1 * (2 * B ^ 2) := mul_le_mul_of_nonneg_right hweight (by positivity)
    _ = _ := by dsimp [B]; ring

end RieszChaos.ProofsB
