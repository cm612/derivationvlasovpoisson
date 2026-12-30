module

public import RieszChaos.Proofs.BackwardErrorFinal
public import RieszChaos.Proofs.BackwardPairing
public import RieszChaos.Proofs.RegBackwardData
public import RieszChaos.Proofs.RegBackward2
public import RieszChaos.Estimates.BackwardDefs
public import RieszChaos.Setting.Linearised
public import RieszChaos.Setting.ParticleFlow
public import RieszChaos.Setting.Measures
public import RieszChaos.Setting.Empirical
public import RieszChaos.Infra.TraceLog
public import RieszChaos.Estimates.MicroDefs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# The backward quadratic observable (`lem:backward`)

This module states Lemma 7 (`lem:backward`, `eq:backward`) of
`Coulomb-subcritical-rev1.tex`, TeX 496–558.  It uses the regularised
propagator but the true Newton transport, and carries a concrete jointly
continuous phase-`C¹` representative of `P_{s,t}^R = I-(U_{t,s}^R)^*U_{t,s}^R`
and a spectral resolution of `A_t^R` for the trace-log identity. All backward
data are universally quantified in the lemma statements.

The error `backwardError` is defined as the exact residual of `eq:backward`;
thus the transport identity is proved by algebra.  The analytic assertion is
the final convergence of its uniform first norm.  Inner and outer suprema and
the first norm are valued in `ℝ≥0∞`, so unbounded errors cannot disappear
through real `sSup` or junk-integral conventions.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology InnerProduct InnerProductSpace ENNReal

namespace RieszChaos

/-- **Open existence node (regularised backward data).** For `R > 0`, the
regularised propagator has spectral data and a jointly continuous phase-`C¹`
kernel representative with bounded phase derivatives, initial-time
differentiability, symmetry and separate centring, as required by
`lem:backward` (TeX 496–505, 523–537, 560–562). -/
theorem exists_regularisedBackwardData {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) :
    Nonempty (RegularisedBackwardData α T f χ R) :=
  Proofs.exists_regularisedBackwardData_proof hα hbase hχ hR

/-! ## The exact transport remainder -/

/-- The exact residual `E_{s,t}` of `eq:backward`: Newton transport of
`B_N(P)`, plus `B_N(b_s^R)` and `⟨P,T_s⟩`, minus the quadratic pair term.
The fixed-frame pairing equals the physical pairing by the Vlasov frame. -/
noncomputable def backwardError {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {R : ℝ} (D : RegularisedBackwardData α T f χ R)
    {N : ℕ} (S : ℝ → Config N → Config N) (s t : ℝ) (Z : Config N) : ℝ :=
  particleTransportDerivative T S
      (fun r Z => pairKernelAverage (backwardPhysicalKernel D r t) Z) s Z +
    pairKernelAverage (bKernel (regularisedLinearisedKernel α χ R f) s) Z +
    kernelPairing (vlasovMeasure f 0) (D.Pkernel s t)
      (pulledBackKernel α f D.base.Φ s) -
    pairKernelAverage (backwardQuadraticKernel D s t) Z

/-- The proposition `eq:backward`, with `backwardError` as its exact
residual (TeX 510–518). -/
def BackwardParticleIdentity {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {R : ℝ} (D : RegularisedBackwardData α T f χ R)
    {N : ℕ} (S : ℝ → Config N → Config N) (s t : ℝ) (Z : Config N) : Prop :=
  particleTransportDerivative T S
      (fun r Z => pairKernelAverage (backwardPhysicalKernel D r t) Z) s Z =
    -pairKernelAverage (bKernel (regularisedLinearisedKernel α χ R f) s) Z -
      kernelPairing (vlasovMeasure f 0) (D.Pkernel s t)
        (pulledBackKernel α f D.base.Φ s) +
      pairKernelAverage (backwardQuadraticKernel D s t) Z +
      backwardError D S s t Z

/-- `eq:backward` follows from the definition of its exact residual. -/
theorem backward_particle_identity {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {R : ℝ} (D : RegularisedBackwardData α T f χ R)
    {N : ℕ} (S : ℝ → Config N → Config N) (s t : ℝ) (Z : Config N) :
    BackwardParticleIdentity D S s t Z := by
  unfold BackwardParticleIdentity backwardError
  ring

/-! ## Operator backward equation and terminal condition -/

/-- The terminal condition `P_{t,t}^R = 0`, proved from the propagator
identity at equal times. -/
theorem backward_terminal {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {R : ℝ} (D : RegularisedBackwardData α T f χ R)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) : P_R D.UR t t = 0 := by
  rw [P_R, D.regularisedPropagator.identity t ht]
  ext x
  simp

/-- The backward operator equation of `lem:backward` (TeX 507–510). -/
theorem lemma_backward_operator {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    (D : RegularisedBackwardData α T f χ R) :
    ∀ s ∈ profileTimeInterval T, ∀ t ∈ profileTimeInterval T,
      backwardOperatorDerivative D s t =
        -b_s D.TR s + (D.TR s)† ∘L P_R D.UR s t + P_R D.UR s t ∘L D.TR s :=
  Proofs.lemma_backward_operator_proof hα hbase hχ hR D

/-! ## Trace-log identity -/

/-- The integrated pairing–trace-log identity of `lem:backward`
(TeX 507–510, 523–537). -/
theorem lemma_backward_traceLog {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    (D : RegularisedBackwardData α T f χ R) :
    (∀ s ∈ profileTimeInterval T, ∀ t ∈ profileTimeInterval T,
      BackwardPairingIntegrable D s t ∧ BackwardTruePairingIntegrable D s t ∧
        BackwardQuadraticIntegrable D s t) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) T,
      IntervalIntegrable (fun s : ℝ => kernelPairing (vlasovMeasure f 0)
        (D.Pkernel s t) (regularisedPulledBackKernel α χ R f D.base.Φ s))
        volume 0 t ∧
      (∫ s in (0 : ℝ)..t, kernelPairing (vlasovMeasure f 0)
        (D.Pkernel s t) (regularisedPulledBackKernel α χ R f D.base.Φ s)) =
        RieszChaos.m (A_t_R D.UR t)) :=
  Proofs.lemma_backward_traceLog_proof hα hbase hχ hR D

/-! ## Uniform terminal-supremum error -/

/-- The inner terminal supremum `sup_{s ≤ t ≤ T} |E_{s,t}|` at a fixed
configuration, valued in `ℝ≥0∞`. -/
noncomputable def backwardErrorInnerSup {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {R : ℝ} (D : RegularisedBackwardData α T f χ R)
    {N : ℕ} (S : ℝ → Config N → Config N) (s : ℝ) (Z : Config N) : ℝ≥0∞ :=
  sSup (Set.range fun t : Set.Icc s T =>
    ENNReal.ofReal |backwardError D S s t.1 Z|)

/-- The first norm under `G_s` of the terminal supremum, as a lintegral. -/
noncomputable def backwardErrorL1 {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {R : ℝ} (D : RegularisedBackwardData α T f χ R)
    {N : ℕ} (S : ℝ → Config N → Config N) (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ Z : Config N, backwardErrorInnerSup D S s Z ∂productLaw f s N

/-- The outer uniform-in-`s` first norm of the backward remainder. -/
noncomputable def backwardErrorSupremum {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {R : ℝ} (D : RegularisedBackwardData α T f χ R)
    {N : ℕ} (S : ℝ → Config N → Config N) : ℝ≥0∞ :=
  sSup (Set.range fun s : Set.Icc (0 : ℝ) T => backwardErrorL1 D S s.1)

/-- For fixed `R > 0` and `1 < α ≤ 2`, the uniform terminal-supremum
backward error tends to zero as `N → ∞` (TeX 518–521, 538–558). -/
theorem lemma_backward_error {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hα2 : α ≤ 2) (hbase : BaseProfile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (hS : ∀ N, IsRieszParticleFlow α (S N))
    (D : RegularisedBackwardData α T f χ R) :
    Tendsto (fun N : ℕ => backwardErrorSupremum D (S N)) atTop (𝓝 0) :=
  Proofs.lemma_backward_error_proof hα1 hα2 hbase hχ hR S hS D

/-- Lemma 7 (`lem:backward`) of `Coulomb-subcritical-rev1.tex`,
TeX 507–521: the backward operator equation, the kernel-integrability and
trace-log identity, the exact particle transport identity, and convergence
of the uniform terminal-supremum error. -/
theorem lemma_backward {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hα2 : α ≤ 2) (hbase : BaseProfile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (hS : ∀ N, IsRieszParticleFlow α (S N))
    (D : RegularisedBackwardData α T f χ R) :
    (∀ s ∈ profileTimeInterval T, ∀ t ∈ profileTimeInterval T,
      backwardOperatorDerivative D s t =
        -b_s D.TR s + (D.TR s)† ∘L P_R D.UR s t + P_R D.UR s t ∘L D.TR s) ∧
    (∀ t ∈ profileTimeInterval T, P_R D.UR t t = 0) ∧
    ((∀ s ∈ profileTimeInterval T, ∀ t ∈ profileTimeInterval T,
      BackwardPairingIntegrable D s t ∧ BackwardTruePairingIntegrable D s t ∧
        BackwardQuadraticIntegrable D s t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T,
        IntervalIntegrable (fun s : ℝ => kernelPairing (vlasovMeasure f 0)
          (D.Pkernel s t) (regularisedPulledBackKernel α χ R f D.base.Φ s))
          volume 0 t ∧
        (∫ s in (0 : ℝ)..t, kernelPairing (vlasovMeasure f 0)
          (D.Pkernel s t) (regularisedPulledBackKernel α χ R f D.base.Φ s)) =
          RieszChaos.m (A_t_R D.UR t))) ∧
    (∀ N s t Z, BackwardParticleIdentity D (S N) s t Z) ∧
    Tendsto (fun N : ℕ => backwardErrorSupremum D (S N)) atTop (𝓝 0) := by
  let hα : IsRieszExponent α := ⟨hα1, hα2.trans_lt (by norm_num)⟩
  refine ⟨lemma_backward_operator hα hbase hχ hR D, ?_,
    lemma_backward_traceLog hα hbase hχ hR D, ?_,
    lemma_backward_error hα1 hα2 hbase hχ hR S hS D⟩
  · intro t ht
    exact backward_terminal D ht
  · intro N s t Z
    exact backward_particle_identity D (S N) s t Z

end RieszChaos
