module

public import RieszChaos.Soft.Trajectory
public import RieszChaos.Soft.GaussianApproxDefs
public import RieszChaos.ProofsB.SoftGaussianLimitProof
public import RieszChaos.ProofsB.SoftGaussianLimitUnique
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Gaussian limit models for `theo:soft` (B19, TeX 3020–3039)

This module defines the limiting Gaussian pair of Theorem 19: two independent
standard Brownian motions `B`, `B̃` on a probability space together with
continuous paths in `C([0,T],ℝ) × C([0,M],ℝ)` which are almost surely

* `t ↦ B(2β(t))` on `0 ≤ t ≤ T`,
* `u ↦ κ u + B̃(2κ u)` on `0 ≤ u ≤ M`.

The structure `SoftGaussianLimit` carries the probability space, both
Brownian motions, their independence, the continuous-path random variables,
measurability of the pair, and the a.e. path identities.  The theorem
`theorem_soft` quantifies over all such models, so no Brownian space or
continuous modification is chosen silently.  Existence of a model
(`exists_softGaussianLimit`) uses `continuousOn_softBeta` and the product
Wiener space; uniqueness (`softGaussianLimit_measure_unique`) is proved from
the tagged-time finite-dimensional distributions.

Degenerate parameters are respected: `t ↦ B(Real.toNNReal (2 β t))` and
`u ↦ B̃(Real.toNNReal (2 κ u))` are total continuous paths; on `[0,T]` and
`[0,M]` with `β,κ ≥ 0` the `Real.toNNReal` is the identity.
-/

@[expose] public section

open MeasureTheory Filter ProbabilityTheory
open scoped Topology NNReal ENNReal

namespace RieszChaos

/-- **Existence of the Gaussian limit model.**  Under `SoftSetup`, for every
`0 < T ≤ T0` and `0 < M`, independent standard Brownian motions and continuous
paths `t ↦ B(2β(t))` and `u ↦ κ u + B̃(2κ u)` exist on a probability space.
The proof uses the product Wiener space and `continuousOn_softBeta`. -/
theorem exists_softGaussianLimit {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds}
    {f : ℝ → Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ}
    (h : SoftSetup σ T0 χ B f fd) {T M : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    (hMpos : 0 < M) :
    Nonempty (SoftGaussianLimit (softBeta f) (softKappa f) T M) := by
  apply ProofsB.nonempty_softGaussianLimit_of_continuousOn ?_ hTpos hMpos
  exact (continuousOn_softBeta h.limiting.toSoftProfileCoulomb).mono
    (fun t ht => ⟨ht.1, ht.2.trans hT⟩)

/-- **Uniqueness of the Gaussian limit law.**  Any two models
`SoftGaussianLimit β κ T M` have the same law on
`C([0,T],ℝ) × C([0,M],ℝ)`: their tagged-time finite-dimensional distributions
agree, and these determine the law on continuous paths. -/
theorem softGaussianLimit_measure_unique {β : ℝ → ℝ} {κ T M : ℝ}
    (L₁ L₂ : SoftGaussianLimit β κ T M) :
    softGaussianLaw L₁ = softGaussianLaw L₂ :=
  ProofsB.softGaussianLimit_measure_unique L₁ L₂

end RieszChaos
