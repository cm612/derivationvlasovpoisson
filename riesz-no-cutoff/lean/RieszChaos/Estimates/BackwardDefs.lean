module

public import RieszChaos.Setting.Linearised
public import RieszChaos.Setting.ParticleFlow
public import RieszChaos.Setting.Measures
public import RieszChaos.Setting.Empirical
public import RieszChaos.Infra.TraceLog
public import RieszChaos.Estimates.Micro
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Regularised backward data: definitions

Frozen definitions moved verbatim from `RieszChaos/Estimates/Backward.lean`
(the structure `RegularisedBackwardData` and the operator derivative
`backwardOperatorDerivative`), so that the proof files
`RieszChaos/Proofs/RegBackward*.lean` can import them. Proof files never
import `Backward.lean`.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology InnerProduct InnerProductSpace ENNReal

namespace RieszChaos

/-! ## Regularised propagator, kernel and spectral data -/

/-- Data for the backward lemma: the true and regularised propagators, a
kernel representative of `P_R`, and spectral resolutions of `A_t_R`. -/
structure RegularisedBackwardData (α T : ℝ) (f : ℝ → Phase → ℝ)
    (χ : ℝ → ℝ) (R : ℝ) where
  base : LinearisedPropagatorData α T f
  TR : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0))
  UR : ℝ → ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0))
  regularisedPropagator : IsLinearisedPropagator (profileTimeInterval T)
    (regularisedPulledBackKernel α χ R f base.Φ) TR UR
  Pkernel : ℝ → ℝ → Phase → Phase → ℝ
  /-- Joint continuity in both time variables and both phase variables. -/
  joint_continuous : ContinuousOn
    (fun p : (ℝ × ℝ) × (Phase × Phase) => Pkernel p.1.1 p.1.2 p.2.1 p.2.2)
    ((profileTimeInterval T ×ˢ profileTimeInterval T) ×ˢ
      (Set.univ : Set (Phase × Phase)))
  /-- Joint `C¹` regularity in the two phase variables. -/
  phase_contDiff : ∀ s ∈ profileTimeInterval T, ∀ t ∈ profileTimeInterval T,
    ContDiff ℝ 1 (fun p : Phase × Phase => Pkernel s t p.1 p.2)
  /-- A uniform bound on the kernel representative. -/
  bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T,
    ∀ t ∈ profileTimeInterval T, ∀ z z' : Phase, |Pkernel s t z z'| ≤ C
  /-- A uniform bound on the first phase derivative. -/
  bounded_phase_deriv : ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T,
    ∀ t ∈ profileTimeInterval T, ∀ z z' : Phase,
      ‖fderiv ℝ (fun p : Phase × Phase => Pkernel s t p.1 p.2) (z, z')‖ ≤ C
  /-- Differentiability in the initial time variable, not merely an `fderiv`
  junk value at nondifferentiable points. -/
  differentiable_s : ∀ s ∈ profileTimeInterval T, ∀ t ∈ profileTimeInterval T,
    ∀ z z' : Phase, DifferentiableWithinAt ℝ (fun r : ℝ => Pkernel r t z z')
      (profileTimeInterval T) s
  /-- Pointwise symmetry in the phase variables. -/
  symmetric : ∀ s ∈ profileTimeInterval T, ∀ t ∈ profileTimeInterval T,
    ∀ z z' : Phase, Pkernel s t z z' = Pkernel s t z' z
  /-- Separate centring in the fixed initial Vlasov measure. -/
  centred : ∀ s ∈ profileTimeInterval T, ∀ t ∈ profileTimeInterval T,
    IsSeparatelyCentredKernel (vlasovMeasure f 0) (Pkernel s t)
  represents_Pkernel : ∀ s ∈ profileTimeInterval T, ∀ t ∈ profileTimeInterval T,
    RepresentsIntegralOperator (Pkernel s t) (P_R UR s t)
  spectral : ∀ t ∈ profileTimeInterval T, HasSpectralResolution (A_t_R UR t)

/-- The backward operator derivative of `P_R` in its initial-time variable. -/
noncomputable def backwardOperatorDerivative {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {R : ℝ} (D : RegularisedBackwardData α T f χ R)
    (s t : ℝ) : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0) :=
  fderivWithin ℝ (fun r : ℝ => P_R D.UR r t) (profileTimeInterval T) s 1

end RieszChaos
