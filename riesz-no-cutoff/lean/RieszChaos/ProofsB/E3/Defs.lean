module

public import RieszChaos.ProofsB.E3.RowSup
public import RieszChaos.ProofsB.SoftShortInterval
public import RieszChaos.ProofsB.ECM1OperatorsWeak
public import RieszChaos.ProofsB.ECM1GradAll
public import RieszChaos.ProofsB.ShellTime

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB.E3

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.M6

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

/-- The difference kernel `Q = P_{s,t'} - P_{s,t}` of TeX 3140, in canonical
form on the soft time interval. -/
noncomputable def qKernel
    (hb : ExactCoulombBase σ T0 χ f) (hΦ : IsSoftVlasovFrameOn T0 f Φ)
    (N : ℕ) (s t t' : ℝ) : Phase → Phase → ℝ :=
  fun z z' => m6CanonP hb hΦ N s t' z z' - m6CanonP hb hΦ N s t z z'

/-- The same difference kernel read off the operator record `D.ops.Pkernel`. -/
noncomputable def qKernelD
    (D : ExactCoulombSetup σ T0 χ f)
    (N : ℕ) (s t t' : ℝ) : Phase → Phase → ℝ :=
  fun z z' => D.ops.Pkernel N s t' z z' - D.ops.Pkernel N s t z z'

/-- First-variable phase-gradient kernel (operator norm of the derivative in
the first phase slot). -/
noncomputable def gradNormKernel (Q : Phase → Phase → ℝ) (z z' : Phase) : ℝ :=
  ‖fderiv ℝ (fun w : Phase => Q w z') z‖

/-- Hilbert--Schmidt `L²` norm of the first-variable gradient of a kernel. -/
noncomputable def gradL2 (μ : Measure Phase) (Q : Phase → Phase → ℝ) : ℝ :=
  Real.sqrt (∫ z : Phase, ∫ z' : Phase, (gradNormKernel Q z z') ^ 2 ∂μ ∂μ)

/-- Hilbert--Schmidt `L²` norm of a kernel. -/
noncomputable def hsL2 (μ : Measure Phase) (Q : Phase → Phase → ℝ) : ℝ :=
  Real.sqrt (∫ z : Phase, ∫ z' : Phase, (Q z z') ^ 2 ∂μ ∂μ)

/-- Row `L²` supremum functional `R(Q)` of TeX 3140. -/
noncomputable def rowSupL2 (μ : Measure Phase) (Q : Phase → Phase → ℝ) : ℝ :=
  SoftGrad.rowSupD μ Q

/-- First-variable gradient majorant of the raw attraction part of the
regularised pulled-back kernel, in both slot orientations. -/
noncomputable def rawGradKernel (χ : ℝ → ℝ) (d : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (v : ℝ) (z z' : Phase) : ℝ :=
  ‖fderiv ℝ (fun w : Phase => regRawPulledBackKernel χ d f Φ v w z') z‖ +
    ‖fderiv ℝ (fun w : Phase => regRawPulledBackKernel χ d f Φ v z' w) z‖

/-- `rawGradKernel` restricted to the radius-`a` shell at time `v`. -/
noncomputable def rawGradShell (χ : ℝ → ℝ) (d : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (a v : ℝ) (z z' : Phase) : ℝ :=
  Set.indicator (shellSet Φ a v) (fun p : Phase × Phase => rawGradKernel χ d f Φ v p.1 p.2) (z, z')

/-- First-variable gradient majorant of the time-integrated raw kernel
`v ↦ regRawPulledBackKernel χ d f Φ v`. -/
noncomputable def rawGradTimeKernel (χ : ℝ → ℝ) (d : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (a0 b0 : ℝ) (z z' : Phase) : ℝ :=
  ∫ v in a0..b0, rawGradKernel χ d f Φ v z z'

/-- The first-variable derivative kernel `∂₁ K_v` of the regularised
pulled-back kernel, as a scalar function. -/
noncomputable def kGradNorm (χ : ℝ → ℝ) (d : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (v : ℝ) (z z' : Phase) : ℝ :=
  ‖fderiv ℝ (fun w : Phase => regularisedPulledBackKernel 2 χ d f Φ v w z') z‖

/-- The second-slot derivative kernel `∂₂ K_v`. -/
noncomputable def kSecDerivNorm (χ : ℝ → ℝ) (d : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (v : ℝ) (z z' : Phase) : ℝ :=
  ‖(fderiv ℝ (fun q : Phase × Phase =>
      regularisedPulledBackKernel 2 χ d f Φ v q.1 q.2) (z, z')).comp
    (ContinuousLinearMap.inr ℝ Phase Phase)‖

end RieszChaos.ProofsB.E3
