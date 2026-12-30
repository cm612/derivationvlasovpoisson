module

public import RieszChaos.ProofsB.VarSup.ProcessSweep
public import RieszChaos.ProofsB.VarSup.ProcessBackDeriv
public import RieszChaos.ProofsB.VarSup.OverlapSource
public import RieszChaos.ProofsB.VarSup.ProcessRegular
public import RieszChaos.ProofsB.VarSup.ProcessTraceDeriv
public import RieszChaos.Proofs.BeIdentityE

/-! # Corrected transport of the subcritical likelihood (TeX 605–626) -/

@[expose] public section
namespace RieszChaos.ProofsB

open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {hf : BaseProfile α T f} {m : ℕ}

open scoped InnerProductSpace

variable {χ : ℝ → ℝ} {R : ℝ} {n : ℕ}

/-- Corrected likelihood on the segment ending at t. -/
noncomputable def varSupProcessF (D : RegularisedBackwardData α T f χ R)
    (S : ℝ → Config n → Config n) (C : ConfigObservable n)
    (t : processTimeInterval T) (s : ℝ) (z : Config n) : ℝ :=
  pathLogRatio S f (f 0) s z - C s (S s z) -
    pairKernelAverage (backwardPhysicalKernel D s t) (S s z) +
      RieszChaos.m (-P_R D.UR s t)

/-- The single-particle term left after symmetrizing the pair statistic. -/
noncomputable def varSupProcessSelf (α : ℝ) (f : ℝ → Phase → ℝ)
    (s : ℝ) (z : Config n) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, inner ℝ (velocityScore f s (z i))
    (rieszField α f s (position (z i)))

noncomputable def varSupProcessMicro (α T : ℝ) (f : ℝ → Phase → ℝ)
    (χ : ℝ → ℝ) (R : ℝ) (S : ℝ → Config n → Config n) (C : ConfigObservable n)
    (s : ℝ) (z : Config n) : ℝ :=
  particleTransportDerivative T S C s z +
    pairKernelAverage (fun x y => bKernel (linearisedKernel α f) s x y -
      bKernel (regularisedLinearisedKernel α χ R f) s x y) z

noncomputable def varSupProcessPairing (D : RegularisedBackwardData α T f χ R)
    (s t : ℝ) : ℝ :=
  kernelPairing (vlasovMeasure f 0) (D.Pkernel s t) (pulledBackKernel α f D.base.Φ s) -
    kernelPairing (vlasovMeasure f 0) (D.Pkernel s t)
      (regularisedPulledBackKernel α χ R f D.base.Φ s)

noncomputable def varSupProcessError (D : RegularisedBackwardData α T f χ R)
    (S : ℝ → Config n → Config n) (C : ConfigObservable n)
    (s t : ℝ) (z : Config n) : ℝ :=
  varSupProcessSelf α f s z - varSupProcessMicro α T f χ R S C s z +
    varSupProcessPairing D s t - pairKernelAverage (backwardQuadraticKernel D s t) z -
      Proofs.biBackwardError D S s t z

/-- All regularized pair terms cancel in the transport derivative. -/
theorem varSup_process_error_eq (D : RegularisedBackwardData α T f χ R)
    (S : ℝ → Config n → Config n) (C : ConfigObservable n) (s t : ℝ) (z : Config n) :
    varSupProcessError D S C s t z =
      -pairKernelAverage (bKernel (linearisedKernel α f) s) z + varSupProcessSelf α f s z -
        particleTransportDerivative T S C s z -
        particleTransportDerivative T S
          (fun r y => pairKernelAverage (backwardPhysicalKernel D r t) y) s z +
        -kernelPairing (vlasovMeasure f 0) (D.Pkernel s t)
          (regularisedPulledBackKernel α χ R f D.base.Φ s) := by
  unfold varSupProcessError varSupProcessPairing varSupProcessMicro Proofs.biBackwardError
  rw [← varSup_quad_pair_sub]
  ring

end RieszChaos.ProofsB
