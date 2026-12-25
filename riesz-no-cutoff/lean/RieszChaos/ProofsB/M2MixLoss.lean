module

public import RieszChaos.ProofsB.M2MixLossCore

/-!
# Assembly of the corrected Gaussian quadratic-loss bound

This module proves the corrected empirical-to-Gaussian quadratic-loss
predicate `GaussianQuadraticLossBoundCorrected` for a `PathLossProfile`,
using the abstract replacement bounds `quadratic_loss_upper_replace` and
`quadratic_loss_lower_replace`, the empirical `X`/`Y` laws and covariances,
the Gaussian moment bounds, the spectral Gaussian tails, and the profile
backward-test adjoint `gaussianBackwardTestAdjoint_of_profile`.

The literal `GaussianQuadraticLossBound` is neither used nor modified.
-/

set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped Topology InnerProductSpace RealInnerProductSpace ENNReal BigOperators

namespace RieszChaos

open PathLossMixture

noncomputable section

/-- Uniform-in-`W` form of the corrected mixture quadratic-loss bound:
the constants `cq, Cq` are chosen before `W`. -/
theorem m2mix_quadraticLossBoundCorrected_uniform
    {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f)
    (D : LinearisedPropagatorData 2 T f)
    {Mbound : ℝ}
    (m : ℕ → ℕ) (C3 c0 C6 : ℝ) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    ∃ cq Cq : ℝ, 0 < cq ∧ 0 ≤ Cq ∧
      ∀ (W : Phase → ℝ), IsReferenceMixtureDensity W Mbound →
      ∀ (N : ℕ), 2 ≤ N → ∀ (τ : ℝ), 0 < τ → τ ≤ T →
      ∀ (l : ℕ) (φ : Fin l → Phase → ℝ)
        (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a)),
        Orthonormal ℝ
          (fun a : Fin l => centredTestClass (vlasovMeasure f 0) (φ a) (hφ a)) →
        (∀ a : Fin l, IsCbBound 3 (φ a) (C3 * (m N : ℝ) ^ 6)) →
        (l : ℝ) ≤ C6 * (m N : ℝ) ^ 6 →
        let B := gaussPLTubeCovMatrix D τ φ hφ
        let S := gaussPLMatrixEnergy B
        c0 * τ * Real.log (m N : ℝ) ≤ S → 1 ≤ S →
        (m N : ℝ) ≤ max 2 ((N : ℝ) ^ (1 / 500 : ℝ)) →
          (referenceLaw f W N .mixture τ).real
              {Z : Config N |
                gaussPLQuadraticForm B (gaussPLVectorX D.Φ τ φ Z) > S / 3} +
            (initialProductLaw (f 0) N).real
              {Z0 : Config N |
                gaussPLQuadraticForm B
                  (gaussPLVectorY D τ φ hφ Z0) < 2 * S / 3} ≤
            Cq * Real.exp (-(cq * S)) + (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
  letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  obtain ⟨_, cq, Cq, hcq, hCq, h⟩ :=
    m2mix_quadraticLossBoundCorrected_uniform_core hbase D (Mbound := Mbound) m C3 c0 C6
  exact ⟨cq, Cq, hcq, hCq, h⟩

theorem m2mix_quadraticLossBoundCorrected_of_profile
    {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f)
    (D : LinearisedPropagatorData 2 T f)
    {W : Phase → ℝ} {Mbound : ℝ}
    (hMbound : 0 < Mbound) (hW : IsReferenceMixtureDensity W Mbound)
    (m : ℕ → ℕ) (C3 c0 C6 : ℝ) :
    MixtureQuadraticLossBoundCorrected D.Φ D W Mbound m C3 c0 C6 := by
  letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  obtain ⟨hprob, cq, Cq, hcq, hCq, h⟩ :=
    m2mix_quadraticLossBoundCorrected_uniform_core hbase D (Mbound := Mbound) m C3 c0 C6
  exact ⟨hprob, rfl, cq, Cq, hcq, hCq, h W hW⟩

/-- Variant for a frame `Φ` propositionally equal to `D.Φ`. -/
theorem m2mix_quadraticLossBoundCorrected_of_profile_eq
    {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f)
    (D : LinearisedPropagatorData 2 T f)
    {W : Phase → ℝ} {Mbound : ℝ}
    (hMbound : 0 < Mbound) (hW : IsReferenceMixtureDensity W Mbound)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : Φ = D.Φ)
    (m : ℕ → ℕ) (C3 c0 C6 : ℝ) :
    MixtureQuadraticLossBoundCorrected Φ D W Mbound m C3 c0 C6 := by
  subst hΦ
  exact m2mix_quadraticLossBoundCorrected_of_profile hbase D hMbound hW m C3 c0 C6

end

end RieszChaos
