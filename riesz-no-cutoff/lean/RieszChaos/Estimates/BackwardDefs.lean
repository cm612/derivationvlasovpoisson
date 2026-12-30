module

public import RieszChaos.Setting.Linearised
public import RieszChaos.Setting.ParticleFlow
public import RieszChaos.Setting.Measures
public import RieszChaos.Setting.Empirical
public import RieszChaos.Infra.TraceLog
public import RieszChaos.Estimates.MicroDefs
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

/-- Composition of two real integral kernels with respect to `μ`. -/
noncomputable def kernelComposition (μ : Measure Phase)
    (P Q : Phase → Phase → ℝ) (z z' : Phase) : ℝ :=
  ∫ w : Phase, P z w * Q w z' ∂μ

/-- The Hilbert–Schmidt pairing of two real kernels, as an iterated integral
of their pointwise product (TeX 514–518). -/
noncomputable def kernelPairing (μ : Measure Phase)
    (P Q : Phase → Phase → ℝ) : ℝ :=
  ∫ z : Phase, (∫ z' : Phase, P z z' * Q z z' ∂μ) ∂μ

/-- The physical representative of the fixed-frame backward kernel, using
the backward Vlasov characteristic `Φ_{0,s}`. -/
noncomputable def backwardPhysicalKernel {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {R : ℝ} (D : RegularisedBackwardData α T f χ R)
    (s t : ℝ) (z z' : Phase) : ℝ :=
  D.Pkernel s t (D.base.Φ 0 s z) (D.base.Φ 0 s z')

/-- The physical quadratic kernel
`P(T^R-T)+(T^R-T)^*P` in `eq:backward`. -/
noncomputable def backwardQuadraticKernel {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {R : ℝ} (D : RegularisedBackwardData α T f χ R)
    (s t : ℝ) : Phase → Phase → ℝ :=
  let μ := vlasovMeasure f s
  let P := backwardPhysicalKernel D s t
  let Q := fun z z' => regularisedLinearisedKernel α χ R f s z z' -
    linearisedKernel α f s z z'
  fun z z' => kernelComposition μ P Q z z' +
    kernelComposition μ (transposedKernel Q) P z z'

/-- Integrability of the kernel pairing, needed for the trace-log identity. -/
def BackwardPairingIntegrable {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {R : ℝ} (D : RegularisedBackwardData α T f χ R)
    (s t : ℝ) : Prop :=
  Integrable (fun p : Phase × Phase => D.Pkernel s t p.1 p.2 *
    regularisedPulledBackKernel α χ R f D.base.Φ s p.1 p.2)
    ((vlasovMeasure f 0).prod (vlasovMeasure f 0))

/-- Integrability of the fixed-frame pairing with the true generator. -/
def BackwardTruePairingIntegrable {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {R : ℝ} (D : RegularisedBackwardData α T f χ R)
    (s t : ℝ) : Prop :=
  Integrable (fun p : Phase × Phase => D.Pkernel s t p.1 p.2 *
    pulledBackKernel α f D.base.Φ s p.1 p.2)
    ((vlasovMeasure f 0).prod (vlasovMeasure f 0))

/-- Integrability of both compositions in the physical quadratic kernel. -/
def BackwardQuadraticIntegrable {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {R : ℝ} (D : RegularisedBackwardData α T f χ R)
    (s t : ℝ) : Prop :=
  let μ := vlasovMeasure f s
  let P := backwardPhysicalKernel D s t
  let Q := fun z z' => regularisedLinearisedKernel α χ R f s z z' -
    linearisedKernel α f s z z'
  (∀ z z' : Phase, Integrable (fun w : Phase => P z w * Q w z') μ) ∧
    (∀ z z' : Phase, Integrable (fun w : Phase =>
      transposedKernel Q z w * P w z') μ)

end RieszChaos
