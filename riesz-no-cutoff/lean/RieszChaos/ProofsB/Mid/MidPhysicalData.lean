module
public import RieszChaos.ProofsB.Mid.MidRawShiftedResidual
public import RieszChaos.ProofsB.Mid.MidRawCertificate
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set
set_option backward.isDefEq.respectTransparency false
/-- Actual P, Z and W (minus retained T) for one physical scale. -/
noncomputable def midPhysicalP {N : ℕ} (α T : ℝ) (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase) (χ : ℝ → ℝ) (sc : MidScales) : ConfigObservable N :=
  mshPClamp T (sc.h N) (shellSymmetrisedKernel α χ (sc.r N) f) Φ
noncomputable def midPhysicalZ {N : ℕ} (α T : ℝ) (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase) (χ : ℝ → ℝ) (sc : MidScales) : ConfigObservable N :=
  midRawCorrection (fun t=>shlP T (sc.h N) α χ (sc.r N) f Φ (micClamp T t))
    (midAClamped α T χ (sc.c N) (sc.B N) (sc.nu N) (sc.L N) f Φ)
noncomputable def midPhysicalW {N : ℕ} (α T : ℝ) (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase) (χ : ℝ → ℝ) (sc : MidScales) : ℝ → Config N → ℝ :=
  fun s X=>-midRetainedTerm (shlP T (sc.h N) α χ (sc.r N) f Φ s)
    (centredKernel α f χ (sc.B N) (sc.c N) (sc.nu N) Φ s s) X
/-- Eventual fixed-scale conditions; using a threshold rather than
enforcing these for small N is essential to preserve the frozen theorem. -/
def MidPhysicalScales (sc : MidScales) (N : ℕ) : Prop :=
  0<sc.r N ∧ 0<sc.h N ∧ sc.h N ≤ 1 ∧ 0<sc.c N ∧ sc.c N ≤ sc.B N ∧ 0<sc.nu N ∧ 0<sc.L N ∧ sc.L N ≤ 1
/-- All fixed-scale structural and integrability obligations. -/
structure MidPhysicalFixed {N : ℕ} (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ) (sc : MidScales)
    (S : ℝ → Config N → Config N) (P Z : ConfigObservable N) (W : ℝ → Config N → ℝ) : Prop where
  symP : ∀ t (τ : Equiv.Perm (Fin N)) X,P t (X∘τ)=P t X
  symZ : ∀ t (τ : Equiv.Perm (Fin N)) X,Z t (X∘τ)=Z t X
  measP : Measurable (Function.uncurry P)
  measZ : Measurable (Function.uncurry Z)
  tdP : TransportDifferentiable T S P
  tdZ : TransportDifferentiable T S Z
  intP : ∀ s∈Icc (0:ℝ) T,Integrable (P s) (productLaw f s N)
  intZ : ∀ s∈Icc (0:ℝ) T,Integrable (Z s) (productLaw f s N)
  intZ2 : ∀ s∈Icc (0:ℝ) T,Integrable (fun X=>Z s X^2) (productLaw f s N)
  measW : ∀ s∈Icc (0:ℝ) T,AEStronglyMeasurable (W s) (productLaw f s N)
  intW2 : ∀ s∈Icc (0:ℝ) T,Integrable (fun X=>W s X^2) (productLaw f s N)
  intE₁ : ∀ s∈Icc (0:ℝ) T,Integrable (fun X=>particleTransportDerivative T S P s X+
    pairKernelAverage (shellSymmetrisedKernel α χ (sc.r N) f s) X+W s X) (productLaw f s N)
  intE₂ : ∀ s∈Icc (0:ℝ) T,Integrable (fun X=>particleTransportDerivative T S Z s X-W s X) (productLaw f s N)
end RieszChaos.ProofsB
