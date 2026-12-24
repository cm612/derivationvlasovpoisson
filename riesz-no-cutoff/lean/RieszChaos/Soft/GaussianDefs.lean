module

public import RieszChaos.Soft.Trajectory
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
continuous modification is chosen silently.  The definitions are in this file; the open nodes, existence of a model
(`exists_softGaussianLimit`) and uniqueness of its law
(`softGaussianLimit_measure_unique`) are in `Soft/GaussianApprox.lean`; they use
continuity of `β` (`continuousOn_softBeta`) and the standard Kolmogorov
extension/continuity construction of independent Brownian motions.

Degenerate parameters are respected: `t ↦ B(Real.toNNReal (2 β t))` and
`u ↦ B̃(Real.toNNReal (2 κ u))` are total continuous paths; on `[0,T]` and
`[0,M]` with `β,κ ≥ 0` the `Real.toNNReal` is the identity.
-/

@[expose] public section

open MeasureTheory Filter ProbabilityTheory
open scoped Topology NNReal ENNReal

namespace RieszChaos

/-- Finite-dimensional independence of two processes `B, B̃ : ℝ≥0 → Ω → ℝ`:
for every pair of finite time sets `I, J`, the restricted finite-dimensional
random vectors are independent under `μ`.  This is the standard
finite-dimensional meaning of independence of two Brownian motions and
avoids choosing a product-measurable structure on all of `ℝ≥0 → ℝ`. -/
def softIndependentBrownian {Ω : Type} {mΩ : MeasurableSpace Ω}
    (B Btilde : ℝ≥0 → Ω → ℝ) (μ : Measure Ω) : Prop :=
  ∀ I J : Finset ℝ≥0,
    @IndepFun Ω (↥I → ℝ) (↥J → ℝ) mΩ inferInstance inferInstance
      (fun ω => I.restrict (fun t => B t ω))
      (fun ω => J.restrict (fun t => Btilde t ω)) μ

/-- A probability-space model for the joint Gaussian limit of Theorem 19
(TeX 3023–3027): independent standard Brownian motions `B`, `B̃` and
continuous paths realizing `B(2β(t))` and `κ u + B̃(2κ u)` almost surely. -/
structure SoftGaussianLimit (β : ℝ → ℝ) (κ T M : ℝ) where
  Ω : Type
  mΩ : MeasurableSpace Ω
  μ : Measure Ω
  prob : @IsProbabilityMeasure Ω mΩ μ
  B : ℝ≥0 → Ω → ℝ
  Btilde : ℝ≥0 → Ω → ℝ
  brownian_B : @IsBrownianReal Ω mΩ B μ
  brownian_Btilde : @IsBrownianReal Ω mΩ Btilde μ
  independent : @softIndependentBrownian Ω mΩ B Btilde μ
  pathFirst : Ω → C(softTimeInterval T, ℝ)
  pathSecond : Ω → C(softTimeInterval M, ℝ)
  measurable_pair :
    @Measurable Ω (C(softTimeInterval T, ℝ) × C(softTimeInterval M, ℝ))
      mΩ inferInstance (fun ω => (pathFirst ω, pathSecond ω))
  ae_pathFirst : ∀ᵐ ω ∂μ, ∀ t : softTimeInterval T,
    pathFirst ω t = B (Real.toNNReal (2 * β t.1)) ω
  ae_pathSecond : ∀ᵐ ω ∂μ, ∀ u : softTimeInterval M,
    pathSecond ω u = κ * u.1 + Btilde (Real.toNNReal (2 * κ * u.1)) ω

/-- The pair of continuous paths attached to a Gaussian limit model. -/
noncomputable def softGaussianPair {β : ℝ → ℝ} {κ T M : ℝ}
    (L : SoftGaussianLimit β κ T M) (ω : L.Ω) :
    C(softTimeInterval T, ℝ) × C(softTimeInterval M, ℝ) :=
  (L.pathFirst ω, L.pathSecond ω)

/-- The law of the Gaussian limit pair on
`C([0,T],ℝ) × C([0,M],ℝ)`. -/
noncomputable def softGaussianLaw {β : ℝ → ℝ} {κ T M : ℝ}
    (L : SoftGaussianLimit β κ T M) :
    Measure (C(softTimeInterval T, ℝ) × C(softTimeInterval M, ℝ)) := by
  letI : MeasurableSpace L.Ω := L.mΩ
  exact L.μ.map (softGaussianPair L)

end RieszChaos
